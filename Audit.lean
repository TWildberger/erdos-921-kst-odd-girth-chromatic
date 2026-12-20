/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All four public theorems in `Solution.lean` (`Erdos921.erdos_921`,
   `Erdos921.kst_finite_odd_cycle_upper_bound`, `Erdos921.schrijver_chromatic_and_odd_girth`,
   and `Erdos921.octahedral_tucker`) depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share the exact byte-for-byte public definition and
   target statement prefix (`SimpleGraph.cycleLengths`, `SimpleGraph.oddCycleLengths`, and
   `Erdos921.erdos_921`).
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos921.erdos_921,
    ``Erdos921.kst_finite_odd_cycle_upper_bound,
    ``Erdos921.schrijver_chromatic_and_odd_girth,
    ``Erdos921.octahedral_tucker
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startMarker := "namespace SimpleGraph"
  let endMarker :=
    "            ∃ l ∈ G.oddCycleLengths, (l : ℝ) ≤ c₂ * (n : ℝ) ^ (1 / ((k : ℝ) - 2))) := by"
  let chalTail := (chalSrc.splitOn startMarker).drop 1
  let solTail := (solSrc.splitOn startMarker).drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn endMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ endMarker)) then
        throwError "Solution.lean declaration prefix diverges from frozen Challenge.lean!"
    | [] => throwError "End marker missing in Challenge.lean"
  | _, _ => throwError "Expected single SimpleGraph declaration block"

#check Erdos921.erdos_921
#check Erdos921.kst_finite_odd_cycle_upper_bound
#check Erdos921.schrijver_chromatic_and_odd_girth
#check Erdos921.octahedral_tucker
