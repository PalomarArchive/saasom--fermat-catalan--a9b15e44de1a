module

public import Lean
import all FermatCatalan.Solution

/-!
# Audit of the Fermat–Catalan theorem

The build checks the project proofs. Run `FermatCatalan.Audit.sweep` in a full
environment to inspect the dependencies of the result across module boundaries.
-/

namespace FermatCatalan.Audit
open Lean

private meta def allowed := #[`propext, `Classical.choice, `Quot.sound]

#print axioms FermatCatalanConjecture.fermat_catalan

run_meta do
  let env ← getEnv
  for name in #[`FermatCatalan.Challenge, `Challenge] do
    if (env.getModuleIdx? name).isSome then throwError "imported {name}"
  let some i := env.getModuleIdx? `FermatCatalan.Solution | throwError "missing solution"
  let decls := env.header.moduleData[i.toNat]!.constants
  let mut count : Nat := 0
  for decl in decls do
    for ax in ← Lean.collectAxioms decl.name do
      unless allowed.contains ax do throwError "{decl.name} uses {ax}"
    let some body := decl.value? (allowOpaque := true) | throwError "no body for {decl.name}"
    let .ok ty := Lean.Kernel.check env {} body | throwError "invalid body {decl.name}"
    unless Lean.Kernel.isDefEqGuarded env {} ty decl.type do throwError "type mismatch {decl.name}"
    if let .thmInfo _ := decl then count := count + 1
  logInfo m!"Rechecked {decls.size} solution declarations including {count} proofs"

/-- Check the transitive closure, including private proofs and opaque bodies,
and verify that the additive bound and its OpenAI input occur in the proof. -/
public meta def sweep : MetaM Unit := do
  let env ← getEnv
  let mut todo := #[``FermatCatalanConjecture.fermat_catalan]
  let mut seen : NameHashSet := {}
  let mut axioms : NameSet := {}
  let mut modules : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing dependency {n}"
    if let some i := env.getModuleIdxFor? n then
      modules := modules.insert env.header.moduleNames[i.toNat]!
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "unexpected axiom {n}"
      axioms := axioms.insert n
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then
      todo := todo ++ v.getUsedConstants
    if let .inductInfo i := c then
      todo := todo ++ i.all.toArray ++ i.ctors.toArray
    if let .recInfo r := c then
      todo := todo ++ r.all.toArray
      for rule in r.rules do todo := todo ++ rule.rhs.getUsedConstants
  for n in #[`EffectiveGranville.effective_granville_additive,
      `EffectiveGranville.Descent.strong, `EffectiveRoth.impossible,
      `OAI.NumberTheory.EffectiveVojta.Obstruction.probe_obstruction_of_networks] do
    unless seen.contains n do throwError "missing expected dependency {n}"
    logInfo m!"Uses {n}"
  for n in #[`OAI.NumberTheory.ABC.Effective.log_radical_bound,
      `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul] do
    if seen.contains n then throwError "unexpected use of {n}"
  let axs := axioms.toArray.qsort Name.lt
  unless axs == allowed do throwError "unexpected axiom set {axs}"
  let oai := modules.toArray.filter fun n => (`OAI).isPrefixOf n
  logInfo m!"{seen.size} declarations in {modules.toArray.size} modules ({oai.size} OAI), axioms={axs}"

end FermatCatalan.Audit
