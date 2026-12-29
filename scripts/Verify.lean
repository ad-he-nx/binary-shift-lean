module

import all BinaryShift
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Verify.lean` after `lake build`.
The two sample uses instantiate rank two and a concrete Bernoulli input.
The final check follows dependencies of all project declarations, including
private helpers, with the same collector used by Lean's `#print axioms`.
-/
open BinaryShift

#check BinaryShift.Paper.theorem2
#print axioms BinaryShift.Paper.theorem2
#print axioms BinaryShift.Cycle.eq_top_of_strongly_connected
#print axioms BinaryShift.finite_index_strict
#print axioms BinaryShift.projective_limit_ae_constant
#check BinaryShift.theorem2
#print axioms BinaryShift.theorem2
#print axioms BinaryShift.counterexample
#print axioms BinaryShift.Realizes.centered_moment

example : ∃ F : X 0 → ℝ, Geometry 0 F := (theorem2.{0} 0).1

example (r : ℕ) : Realizes.{0} fairBits (realization r fairBits) :=
  (theorem2.{0} r).2.1 fairBits fairBits_ergodic fairBits_atomless

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`BinaryShift).isPrefixOf mod.module then
      count := count + 1
      names := names ++ data.constNames
  for thm in #[``BinaryShift.Paper.theorem2, ``BinaryShift.Cycle.eq_top_of_strongly_connected,
               ``BinaryShift.finite_index_strict, ``BinaryShift.projective_limit_ae_constant,
               ``BinaryShift.theorem2, ``BinaryShift.counterexample] do
    unless names.contains thm do
      throwError "Missing theorem {thm}"
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : Array Name := #[]
  for decl in names do
    for ax in (← collectAxioms decl) do
      unless standard.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
      unless found.contains ax do
        found := found.push ax
  logInfo m!"Checked {names.size} declarations in {count} project modules."
  logInfo m!"All transitive axioms {found}"
