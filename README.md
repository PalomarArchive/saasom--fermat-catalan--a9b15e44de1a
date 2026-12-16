# The Fermat–Catalan conjecture

[**FermatCatalanConjecture.fermat_catalan**](FermatCatalan/Solution.lean#L398)
proves unconditionally that the set of ordered triples $(a^p,b^q,c^r)$ is finite, where
$a,b,c$ are pairwise coprime positive integers, $p,q,r$ are positive integers and

$$
a^p+b^q=c^r,\qquad \frac1p+\frac1q+\frac1r<1.
$$

All six integers vary. In the [statement](FermatCatalan/Challenge.lean), the entries
of `FermatCatalanSet'` list the bases at indices 0–2 and exponents at indices 3–5.
Coprimality concerns distinct base **indices**. Positivity makes the three real
reciprocals well-defined. The image `FermatCatalanSet` counts each triple once.
For example, $1^p+2^3=3^2$ gives $(1,8,9)$ for every $p\ge 7$. Exchanging the
summands gives a different ordered triple.

## Why a uniform bound matters

Darmon and Granville's [1995 paper](https://doi.org/10.1112/blms/27.6.513)
states both Theorem 2 for fixed exponents and the Fermat–Catalan conjecture
[(2)′, p. 515](https://www.math.mcgill.ca/~darmon/pub/Articles/Research/12.Granville/pub12.pdf#page=3).
Finiteness for each signature alone gives no uniform bound. For researchers
studying generalized Fermat equations, the point here is a **single height
bound for every signature**, including the extremal $(2,3,7)$. The proof
tracks a constant from a general theorem on binary forms all the way to a box
in $\mathbb N^3$. It implements the classical abc argument of §5.2, pp. 532–533,
with the abc hypothesis discharged inside Lean. See also Waldschmidt,
[§3.3, Conjecture 11](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/abcLahoreProceedings.pdf#page=9)
for the reciprocal gap. His Conjecture 11 is phrased in six-tuples.
We count triples of power values as in (2)′, so the unit-base family above
contributes just one ordered triple in the displayed order.

The [single comparison](comparator.json) is the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Wikipedia/FermatCatalanConjecture.lean#L30-L60)
listed in [FC100OpenSet2, line 200](https://github.com/google-deepmind/formal-conjectures/blob/2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a/FormalConjectures/Subsets/FC100OpenSet2.lean#L200).
The fixed-exponent `darmon_granville` variant and Beal's conjecture are outside
its scope. We do not enumerate the solutions or assert a sharp bound.
Hotta's [preprint, Theorem 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2)
claims a classification up to exchange of summands. That stronger claim plays
no role here.

## Proof

1. **Get abc from a cubic.** In [the cubic specialization](FermatCatalan/Solution.lean#L85-L155),
   take coprime positive summands $A+B=C$. The monic polynomial $X^2-X$
   is primitive and separable over the rationals. Its degree-three
   homogenization $XY(X-Y)$ has value $ABC$ at the coprime pair $(C,A)$.
   The logarithmic projective height is $\log C$ and the coefficient
   height is $1+\log 2$. Write $R(m)$ for [`granvilleCutoff 3 m`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Statement.lean#L18-L32).
   For $\delta>0$ set $e=\delta/(1+\delta)$ and
   $D=3(1+\log 2)R(\lceil 1/e\rceil)$. The imported
   [additive inequality](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean#L24-L32)
   gives $(1-e)\log C<\log\operatorname{rad}(ABC)+D$.
   Exponentiating yields the local `effective_abc` estimate
   $C\le K(\delta)\operatorname{rad}(ABC)^{1+\delta}$ with
   $K(\delta)=\exp((1+\delta)D)$. Each prime counts once.

2. **Separate the reciprocal sum from one.** The [local case analysis](FermatCatalan/Solution.lean#L192-L280)
   clears denominators and sorts the exponents. A least exponent of one
   is impossible. If it is at least four the sum is at most $3/4$.
   With least exponent three, two threes force the last exponent to be
   at least four. With least exponent two, the next cannot be two.
   A three forces the last to be at least seven, a four forces at least
   five, and otherwise both remaining exponents are at least five.
   Hence the sum is at most $41/42$, attained at $(2,3,7)$.

3. **Bound the values.** Put $A=a^p$, $B=b^q$, $C=c^r$. Coprimality of
   $a,b$ passes to $A,B$. Radicals are submultiplicative and unchanged by
   positive powers. Since $A,B\le C$, [the height argument](FermatCatalan/Solution.lean#L282-L371)
   gives $\operatorname{rad}(ABC)\le abc\le C^{41/42}$. At $\delta=1/82$
   the cubic error is $1/83$ and $(41/42)(83/82)=83/84$.
   Thus $C\le K(1/82) C^{83/84}$. Dividing by the positive power
   and raising to the 84th power yields $C\le K(1/82)^{84}$.

4. **Pass to the image.** With $H=\lceil K(1/82)^{84}\rceil$ we have
   $\max(A,B,C)\le H$. The [finite-box lemma](FermatCatalan/Solution.lean#L372-L389)
   places all triples with coprime first two bases in $\{0,\ldots,H\}^3$.
   The final proof extracts those two indices from pairwise coprimality
   and expands the interval sum over $\{3,4,5\}$. The claimed image is a
   subset. This explicit bound is internal and uses real exponentials
   and ceilings. Lean does not evaluate it or certify a search algorithm.

## Sources and other formalizations

The proof imports `Solution` from **GranvilleRidout**
([PALOMAR-2026-12-15-000053](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000053-v1.json)).
Its [third-party notices](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/THIRD_PARTY_NOTICES.md)
describe the port of [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory).
The dependency uses Witt-ring constructions and the integer probe obstruction
via `EffectiveRoth.impossible`. The local cubic argument adapts
[ABCSolution](https://github.com/saasom/effective-abc-via-granville/blob/3f6735b113c8607edf393e0f58c1f436029c5121/ABCSolution.lean)
from a withdrawn submission with no dependency on that package. The
parameterized reduction adapts our internal MathMoonshots proofs and is
included here in full. [Metadata](formalization.yaml) gives the sources,
revisions and additional comparisons.

**Priority is unknown.** Independent Lean proofs share upstream mathematics.
We inspected their sources without importing or rechecking their proofs.
Chiba and Liu also give explicit bounds. We claim no improvement in size.
Here the multiplier comes from the additive inequality for binary forms.
The local height lemma accepts any function K satisfying `EffectiveABC K`.
The proof supplies the cubic multiplier.

| Development | Relation to this result |
|---|---|
| [Fumito Chiba](https://github.com/fchiba002-sys/fermat-catalan-lean/blob/00e9a5bdebc9ae95acf008e388920c76091c66eb/ComparatorChallenges/FermatCatalanSolution.lean#L338-L355) | Same unconditional target on Lean 4.34.1 via OpenAI's `log_radical_bound`, plus the fixed-exponent variant. |
| [Mark Vladimir Prizmic](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/a5e968273a69d9ebbe54ae6d82c25d23b99f9b5e/lean/openai_unconditional/MarkPort/UnconditionalFermatCatalan.lean) | Unconditional finiteness via OpenAI's `abc.variants.lt_constant_mul`. |
| [Peilin Liu](https://github.com/peilinliu66-dev/jsp-000031-lean/blob/51641a4469262c02a77102b2e742a3fd3720cf4b/JSP031/Search.lean#L108-L120) | A separate formulation using coprimality of the two summands, explicit bounds from OpenAI's effective abc machinery and a correctness proof for finite enumeration. |
| [Steven Hrovat](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000011-v1.json) | The [registered variant](https://github.com/StevenHrovat/abc-consequences-lean/blob/035e0a3b2833e1aa86d45d617278e4f1032af6dc/Solution.lean#L505) takes `ABC.AbcConjecture` as a hypothesis. |

## Local verification

Use Lean 4.35.0 with the committed Lake manifest. The reference snapshot uses
Lean 4.34.1. Both comparison modules reproduce the namespace, definitions and
theorem header verbatim. They use Mathlib in place of the catalogue utilities,
omit catalogue attributes and revise the comments. Only the isolated Challenge
contains a proof placeholder.

```sh
lake --wfail build
lake env leanchecker --verbose FermatCatalan.Solution
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import FermatCatalan.Solution
import FermatCatalan.Audit
#print axioms FermatCatalanConjecture.fermat_catalan
run_meta FermatCatalan.Audit.sweep
LEAN
lake comparator --config comparator.json
```

The [audit](FermatCatalan/Audit.lean) checks every solution declaration and
rejects either challenge import. The full-environment walk requires exactly
`propext`, `Classical.choice` and `Quot.sound`. It checks for the additive theorem
and the OpenAI probe obstruction, and rules out the two specialized abc inputs
named in the audit. On macOS, appending `--inadvisably-no-sandbox` to the last
command disables Linux sandbox isolation. Use that option only for trusted
local sources.

[Apache-2.0](LICENSE). Statement copyright 2025 The Formal Conjectures Authors.
The adapted reduction credits the MathMoonshots Contributors. Sigurd Høystad
is the author and responsible maintainer. Gemini Neon and GPT 6.3 Astra assisted
with the mathematics, Lean proofs, documentation and verification under his direction.
