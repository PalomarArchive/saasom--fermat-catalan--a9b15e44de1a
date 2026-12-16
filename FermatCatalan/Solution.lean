module

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from Formal Conjectures (2c4d229408b2). The imports and documentation
change, and the catalogue attributes and fixed-exponent variant are omitted.

Copyright 2026 MathMoonshots Contributors.
The proof adapts the radical, abc interface and Fermat–Catalan reduction
from MathMoonshots and the split cubic from ABCSolution (3f6735b1).
The additive theorem is applied directly here. Licensed under Apache-2.0.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Solution

/-!
# A uniform bound for Fermat–Catalan values

Apply the additive Granville inequality to the cubic XY(X − Y). The resulting
abc estimate at increment 1/82 leaves a power saving of 1/84, uniformly over
the exponent triples. The final step takes the image in the statement.
-/

@[expose] public section

open scoped Function

namespace FermatCatalanConjecture

/-- The six entries of `f` are positive integers `a, b, c, p, q, r`, in that order.
The bases are coprime at every pair of distinct base indices. We require
`a^p + b^q = c^r` and `1/p + 1/q + 1/r < 1`, with reciprocals taken in ℝ. -/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

/-- The image of all solutions under the map to ordered power values.
Different representations of the same triple contribute one element. -/
def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- Finiteness of the set of value triples as all three exponents vary. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

end FermatCatalanConjecture
end

namespace FermatCatalanConjecture

/-- Each prime dividing n contributes once. This agrees definitionally with
`EffectiveGranville.rad`. The product at one is empty. -/
private def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The abc estimate with its multiplier supplied as a parameter. -/
private def EffectiveABC (K : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K ε * (radical (a * b * c) : ℝ) ^ (1 + ε)

section Cubic
open Real Polynomial EffectiveGranville

/-- Affine polynomial for the cubic XY(X − Y) in the chart Y = 1. -/
private noncomputable abbrev f : ℤ[X] := X ^ 2 - X

private theorem primitive : f.IsPrimitive :=
  (monic_X_pow_sub (by rw [degree_X]; norm_num : (X : ℤ[X]).degree < ↑(2 : ℕ))).isPrimitive

private theorem separable : (f.map (Int.castRingHom ℚ)).Separable := by
  rw [f, Polynomial.map_sub, Polynomial.map_pow, map_X,
    show (X : ℚ[X]) ^ 2 - X = X * (X - C 1) by simp; ring]
  exact separable_X.mul separable_X_sub_C ⟨1, -1, by simp⟩

private theorem deg : f.natDegree = 2 := by
  simp [f, natDegree_sub_eq_left_of_natDegree_lt
    (show (X : ℤ[X]).natDegree < (X ^ 2 : ℤ[X]).natDegree by simp)]

private theorem supp : f.support = {1, 2} := by
  ext i
  simp only [f, mem_support_iff, coeff_sub, coeff_X_pow, coeff_X,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all; omega

private theorem value (a b c : ℕ) (he : a + b = c) :
    homEval f 3 c a = (↑(a * b * c) : ℤ) := by
  subst c
  rw [homEval, supp]
  norm_num [f, coeff_X_pow, coeff_X]
  ring

private theorem ht : height f = 1 + log 2 := by
  rw [height, coeffNorm, supp]
  norm_num [f, coeff_X_pow, coeff_X]

/-- Apply the additive inequality to the entire value at (c,a). -/
private theorem specialize (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (he : a + b = c) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (1 - ε) * log c < log (rad (a * b * c)) + 3 * (1 + log 2) * granvilleCutoff 3 ⌈1 / ε⌉₊ := by
  have cop : c.Coprime a := he ▸ Nat.coprime_self_add_left.mpr hc.symm
  have hv := value a b c he
  have hc' : 0 < c := by omega
  have hh : H c a = log c := by
    simp [H, abs_of_nonneg, max_eq_left (show (a : ℝ) ≤ c by exact_mod_cast (by omega : a ≤ c))]
  have g := effective_granville_additive f 3 primitive separable
    (by rw [deg]; decide) (by rw [deg]) (by decide) ε hε hε' c a cop.isCoprime
    (hv.trans_ne (by positivity))
  rw [hv, Int.natAbs_natCast, hh, ht, show (↑(3 : ℕ) : ℝ) - 2 = 1 by norm_num] at g
  exact g

private theorem finish (c r : ℕ) (hc : 0 < c) (hr : 0 < r) (δ B : ℝ) (hd : 0 < δ)
    (h : (1 - δ / (1 + δ)) * log c < log r + B) :
    (c : ℝ) ≤ exp ((1 + δ) * B) * (r : ℝ) ^ (1 + δ) := by
  rw [rpow_def_of_pos (by positivity), ← exp_add, ← log_le_iff_le_exp (by positivity)]
  rw [show 1 - δ / (1 + δ) = 1 / (1 + δ) by field_simp; ring, one_div, inv_mul_eq_div] at h
  linarith only [(div_lt_iff₀ (by positivity : 0 < 1 + δ)).mp h]

/-- Explicit multiplier for a positive real increment. -/
private noncomputable def multiplier (δ : ℝ) : ℝ :=
  exp ((1 + δ) * (3 * (1 + log 2) * granvilleCutoff 3 ⌈1 / (δ / (1 + δ))⌉₊))

/-- Specialization to positive coprime summands, with error δ/(1+δ). -/
private theorem effective_abc : EffectiveABC multiplier := by
  intro δ hd a b c ha hb hc hcop he
  have hr : 0 < rad (a * b * c) :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact finish c (rad (a * b * c)) hc hr δ _ hd
    (specialize a b c ha hb hcop he _ (by positivity) (by
      rw [div_le_iff₀ (by positivity : 0 < 1 + δ)]
      linarith))

end Cubic

private theorem radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_dvd (n : ℕ) : radical n ∣ n :=
  Nat.prod_primeFactors_dvd n

private theorem radical_le {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (radical_dvd n)

private theorem radical_mul_dvd (a b : ℕ) : radical (a * b) ∣ radical a * radical b := by
  have h := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul (β := ℕ) a b (f := id)
  refine ⟨∏ p ∈ (Nat.gcd a b).primeFactors, p, ?_⟩
  simpa [radical, mul_comm] using h.symm

private theorem radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b :=
  Nat.le_of_dvd (Nat.mul_pos (radical_pos a) (radical_pos b)) (radical_mul_dvd a b)

private theorem radical_pow {n k : ℕ} (hk : 0 < k) : radical (n ^ k) = radical n := by
  unfold radical
  rw [Nat.primeFactors_pow n hk.ne']

/-- Positivity of `K ε` follows automatically from `EffectiveABC K` applied to `1 + 1 = 2`. -/
private theorem EffectiveABC.K_pos {K : ℝ → ℝ} (hABC : EffectiveABC K) {ε : ℝ} (hε : 0 < ε) :
    0 < K ε := by
  have h := hABC ε hε 1 1 2 Nat.one_pos Nat.one_pos (by omega) (by decide) rfl
  have hr : (0 : ℝ) < (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) := by
    positivity [radical_pos (1 * 1 * 2)]
  have h2 : (0 : ℝ) < (2 : ℕ) := by norm_num
  by_contra hle
  push Not at hle
  have hmul : K ε * (radical (1 * 1 * 2) : ℝ) ^ (1 + ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hr.le
  linarith

/-- After clearing denominators we sort the exponents. Only a least exponent
of two or three needs further subdivision. The tight case is (2, 3, 7). -/
private lemma hyperbolic_gap_ordered {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hlt : b * c + a * c + a * b < a * b * c) :
    42 * (b * c + a * c + a * b) ≤ 41 * (a * b * c) := by
  by_cases ha1 : a ≤ 1
  · have : a = 1 := by omega
    subst this
    nlinarith
  by_cases ha4 : 4 ≤ a
  · have hb4 : 4 ≤ b := le_trans ha4 hab
    have hc4 : 4 ≤ c := le_trans hb4 hbc
    have h1 : 4 * (b * c) ≤ a * b * c := by
      simpa [mul_assoc] using Nat.mul_le_mul_right (b * c) ha4
    have h2 : 4 * (a * c) ≤ a * b * c := by
      have := Nat.mul_le_mul_right c (Nat.mul_le_mul_left a hb4)
      linarith
    have h3 : 4 * (a * b) ≤ a * b * c := by
      have := Nat.mul_le_mul_left (a * b) hc4
      linarith
    omega
  by_cases ha3 : a = 3
  · subst ha3
    by_cases hb3 : b = 3
    · subst hb3
      have hc4 : 4 ≤ c := by nlinarith
      nlinarith
    · have hb4 : 4 ≤ b := by omega
      have hc4 : 4 ≤ c := le_trans hb4 hbc
      nlinarith
  have ha2 : a = 2 := by omega
  subst ha2
  by_cases hb2 : b ≤ 2
  · have : b = 2 := by omega
    subst this
    nlinarith
  by_cases hb3 : b = 3
  · subst hb3
    have hc7 : 7 ≤ c := by nlinarith
    nlinarith
  by_cases hb4 : b = 4
  · subst hb4
    have hc5 : 5 ≤ c := by nlinarith
    nlinarith
  have hb5 : 5 ≤ b := by omega
  have hc5 : 5 ≤ c := le_trans hb5 hbc
  nlinarith

/-- Uniform hyperbolic gap: for all positive naturals `p, q, r`, if `1/p + 1/q + 1/r < 1`,
then `1/p + 1/q + 1/r ≤ 41/42`. -/
private theorem hyperbolic_recip_sum_le {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hlt : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hprod : (0 : ℝ) < (p : ℝ) * q * r := by positivity
  have hlt_nat : q * r + p * r + p * q < p * q * r := by
    have hmul : ((1 : ℝ) / p + 1 / q + 1 / r) * ((p : ℝ) * q * r) < 1 * ((p : ℝ) * q * r) :=
      mul_lt_mul_of_pos_right hlt hprod
    have heq : ((1 : ℝ) / p + 1 / q + 1 / r) * ((p : ℝ) * q * r) =
        (q : ℝ) * r + p * r + p * q := by
      field_simp
    rw [heq, one_mul] at hmul
    exact_mod_cast hmul
  have hnat : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
    rcases le_total p q with hpq | hqp
    · rcases le_total q r with hqr | hrq
      · exact hyperbolic_gap_ordered hp hq hr hpq hqr hlt_nat
      · rcases le_total p r with hpr | hrp
        · have := hyperbolic_gap_ordered hp hr hq hpr hrq (by nlinarith)
          nlinarith
        · have := hyperbolic_gap_ordered hr hp hq hrp hpq (by nlinarith)
          nlinarith
    · rcases le_total p r with hpr | hrp
      · have := hyperbolic_gap_ordered hq hp hr hqp hpr (by nlinarith)
        nlinarith
      · rcases le_total q r with hqr | hrq
        · have := hyperbolic_gap_ordered hq hr hp hqr hrp (by nlinarith)
          nlinarith
        · have := hyperbolic_gap_ordered hr hq hp hrq hqp (by nlinarith)
          nlinarith
  have hreal : (42 : ℝ) * ((q : ℝ) * r + p * r + p * q) ≤ 41 * ((p : ℝ) * q * r) := by
    exact_mod_cast hnat
  have hsum : (1 : ℝ) / p + 1 / q + 1 / r = ((q : ℝ) * r + p * r + p * q) / ((p : ℝ) * q * r) := by
    field_simp
  rw [hsum, div_le_div_iff₀ hprod (by norm_num : (0 : ℝ) < 42)]
  linarith

/-- Given the abc multiplier, every coprime positive solution `x ^ p + y ^ q = z ^ r` in the hyperbolic regime
`1 / p + 1 / q + 1 / r < 1` satisfies `(z ^ r : ℝ) ≤ K (1 / 82) ^ 84`. -/
private theorem effectiveABC_implies_fermatCatalan_bound {K : ℝ → ℝ} (hABC : EffectiveABC K)
    {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hcop : Nat.Coprime x y) (heq : x ^ p + y ^ q = z ^ r)
    (hhyp : (1 : ℝ) / p + 1 / q + 1 / r < 1) :
    (z ^ r : ℝ) ≤ K (1 / 82) ^ 84 := by
  have hgap : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 :=
    hyperbolic_recip_sum_le hp hq hr hhyp
  have hKpos : 0 < K (1 / 82) := hABC.K_pos (by norm_num)
  have hxp_pos : 0 < x ^ p := pow_pos hx p
  have hyq_pos : 0 < y ^ q := pow_pos hy q
  have hzr_pos : 0 < z ^ r := pow_pos hz r
  have hcop_pow : Nat.Coprime (x ^ p) (y ^ q) := hcop.pow p q
  have habc := hABC (1 / 82) (by norm_num) (x ^ p) (y ^ q) (z ^ r)
    hxp_pos hyq_pos hzr_pos hcop_pow heq
  have hrad_nat : radical (x ^ p * y ^ q * z ^ r) ≤ x * y * z := by
    calc
      radical (x ^ p * y ^ q * z ^ r)
          ≤ radical (x ^ p * y ^ q) * radical (z ^ r) := radical_mul_le _ _
      _ ≤ radical (x ^ p) * radical (y ^ q) * radical (z ^ r) :=
          Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ = radical x * radical y * radical z := by
          rw [radical_pow hp, radical_pow hq, radical_pow hr]
      _ ≤ x * y * z :=
          Nat.mul_le_mul (Nat.mul_le_mul (radical_le hx) (radical_le hy)) (radical_le hz)
  set C : ℝ := ((z ^ r : ℕ) : ℝ)
  have hC_ge1 : (1 : ℝ) ≤ C := by
    change (1 : ℝ) ≤ ((z ^ r : ℕ) : ℝ)
    exact_mod_cast hzr_pos
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hx_le : (x : ℝ) ≤ C ^ ((1 : ℝ) / p) := by
    have h1 : (x : ℝ) ^ (p : ℝ) ≤ C := by
      rw [Real.rpow_natCast, ← Nat.cast_pow]
      change ((x ^ p : ℕ) : ℝ) ≤ ((z ^ r : ℕ) : ℝ)
      exact_mod_cast (by omega : x ^ p ≤ z ^ r)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
  have hy_le : (y : ℝ) ≤ C ^ ((1 : ℝ) / q) := by
    have h1 : (y : ℝ) ^ (q : ℝ) ≤ C := by
      rw [Real.rpow_natCast, ← Nat.cast_pow]
      change ((y ^ q : ℕ) : ℝ) ≤ ((z ^ r : ℕ) : ℝ)
      exact_mod_cast (by omega : y ^ q ≤ z ^ r)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h2
  have hz_le : (z : ℝ) ≤ C ^ ((1 : ℝ) / r) := by
    have h1 : (z : ℝ) ^ (r : ℝ) ≤ C := by
      rw [Real.rpow_natCast]
      exact_mod_cast le_rfl
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h2
  have hrad_real : (radical (x ^ p * y ^ q * z ^ r) : ℝ) ≤ C ^ (41 / 42 : ℝ) := by
    have h1 : (radical (x ^ p * y ^ q * z ^ r) : ℝ) ≤ (x : ℝ) * y * z := by
      exact_mod_cast hrad_nat
    calc
      (radical (x ^ p * y ^ q * z ^ r) : ℝ)
          ≤ (x : ℝ) * y * z := h1
      _ ≤ C ^ ((1 : ℝ) / p) * C ^ ((1 : ℝ) / q) * C ^ ((1 : ℝ) / r) :=
          mul_le_mul (mul_le_mul hx_le hy_le (by positivity) (by positivity))
            hz_le (by positivity) (by positivity)
      _ = C ^ ((1 : ℝ) / p + 1 / q + 1 / r) := by
          rw [← Real.rpow_add hC_pos, ← Real.rpow_add hC_pos]
      _ ≤ C ^ (41 / 42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC_ge1 hgap
  have hC_le : C ≤ K (1 / 82) * C ^ (83 / 84 : ℝ) := by
    calc
      C ≤ K (1 / 82) * (radical (x ^ p * y ^ q * z ^ r) : ℝ) ^ (1 + (1 / 82 : ℝ)) := by
          simpa [C] using habc
      _ ≤ K (1 / 82) * (C ^ (41 / 42 : ℝ)) ^ (1 + (1 / 82 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hrad_real (by norm_num)) hKpos.le
      _ = K (1 / 82) * C ^ (83 / 84 : ℝ) := by
          rw [← Real.rpow_mul hC_pos.le]
          norm_num
  have hC_root : C ^ (1 / 84 : ℝ) ≤ K (1 / 82) := by
    have hdiv : C / C ^ (83 / 84 : ℝ) ≤ K (1 / 82) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hC_pos _)).mpr hC_le
    calc
      C ^ (1 / 84 : ℝ) = C ^ ((1 : ℝ) - 83 / 84) := by norm_num
      _ = C ^ (1 : ℝ) / C ^ (83 / 84 : ℝ) := Real.rpow_sub hC_pos _ _
      _ = C / C ^ (83 / 84 : ℝ) := by rw [Real.rpow_one]
      _ ≤ K (1 / 82) := hdiv
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hC_root (by norm_num : (0 : ℝ) ≤ 84)
  rw [← Real.rpow_mul hC_pos.le, show (1 / 84 : ℝ) * 84 = 1 by norm_num, Real.rpow_one,
    Real.rpow_ofNat] at hpow
  simpa [C] using hpow

/-- Simultaneous finiteness of distinct Fermat–Catalan triples `(x ^ p, y ^ q, z ^ r)` (including
cases where `x = 1` or `y = 1`). -/
private theorem effectiveABC_implies_fermatCatalan_triples_finite {K : ℝ → ℝ} (hABC : EffectiveABC K) :
    {t : ℕ × ℕ × ℕ |
      ∃ x y z p q r : ℕ,
        0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
        Nat.Coprime x y ∧ (1 : ℝ) / p + 1 / q + 1 / r < 1 ∧
        t = (x ^ p, y ^ q, z ^ r) ∧ x ^ p + y ^ q = z ^ r}.Finite := by
  set B : ℕ := Nat.ceil (K (1 / 82) ^ 84)
  refine ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B))).subset ?_
  rintro ⟨a, b, c⟩ ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hcop, hhyp, ht, heq⟩
  have hbd := effectiveABC_implies_fermatCatalan_bound hABC hx hy hz hp hq hr hcop heq hhyp
  have hzr_le : z ^ r ≤ B := by
    exact_mod_cast hbd.trans (Nat.le_ceil _)
  rcases Prod.mk.inj ht with ⟨rfl, hbc⟩
  rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
  refine ⟨?_, ?_, hzr_le⟩ <;> simp only [Set.mem_Iic] <;> omega

end FermatCatalanConjecture

public section
namespace FermatCatalanConjecture

/-- The Fermat–Catalan conjecture. There are only finitely many distinct
ordered triples `(a^p, b^q, c^r)` from the solutions above, including those
with a base equal to one. -/
theorem fermat_catalan : fermatCatalanConjecture := by
  apply (effectiveABC_implies_fermatCatalan_triples_finite effective_abc).subset
  rintro _ ⟨f, ⟨hpos, hcop, heq, hsum⟩, rfl⟩
  have hab : Nat.Coprime (f 0) (f 1) :=
    hcop (show (0 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) by simp)
      (show (1 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) by simp) (by decide)
  refine ⟨f 0, f 1, f 2, f 3, f 4, f 5, hpos 0, hpos 1, hpos 2,
    hpos 3, hpos 4, hpos 5, hab, ?_, rfl, heq⟩
  rw [show Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} by decide] at hsum
  simpa [add_assoc] using hsum

end FermatCatalanConjecture
