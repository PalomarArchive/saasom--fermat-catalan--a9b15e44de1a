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
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The Fermat–Catalan conjecture

The exponent condition is strict. For example, `1^p + 2^3 = 3^2` gives the
single triple `(1, 8, 9)` for every integer `p ≥ 7`.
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

set_option warn.sorry false in
/-- The Fermat–Catalan conjecture. There are only finitely many distinct
ordered triples `(a^p, b^q, c^r)` from the solutions above, including those
with a base equal to one. -/
theorem fermat_catalan : fermatCatalanConjecture := by
  sorry

end FermatCatalanConjecture
