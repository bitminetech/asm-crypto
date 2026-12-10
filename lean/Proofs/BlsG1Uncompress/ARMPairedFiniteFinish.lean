import Proofs.BlsG1Uncompress.ARMPairedThroughSelect

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)

def finiteFinishEvents (base : Address) (origin : State) :=
  finiteStoreEvents base origin ++
    returnEvents (base + BitVec.ofNat 64 ExitLane.success.offset) (workingStack origin) (origin.readReg64 .lr)

private theorem finish_finite {base : Address} (c : Invocation base) {s chosen : State}
    {x : FieldElement} {root : Nat} (sign : ThroughSign base c.cpu s x root)
    (corrected : ChosenRoot base c.cpu s chosen root) :
    ∃ out, LinkedExecution (imageAt base) chosen (finiteFinishEvents base c.cpu) out ∧ FiniteResult c out x root := by
  obtain ⟨stored, emit, point⟩ := store_finite_traced c corrected.cursor corrected.context
  have keepSaved (p : Address) (inSave : (saveArea c.cpu).Contains p) :
      stored.mem.cells p = (frameMem c.cpu 96#64).cells p := by
    have awayOutput : ¬(output c.cpu).Contains p :=
      fun h => c.stackOutput p ⟨local_inside c 1344 96 (by decide) inSave, h⟩
    have awayZ : ¬(zArea c.cpu).Contains p :=
      fun h => local_disjoint c 1232 48 1344 96 (by decide) (by decide) p ⟨h, inSave⟩
    have awayY : ¬(yArea c.cpu).Contains p :=
      fun h => local_disjoint c 1184 48 1344 96 (by decide) (by decide) p ⟨h, inSave⟩
    exact (point.preserved p awayOutput awayZ).trans ((corrected.frame p awayY (fun h => local_disjoint c 1280 48 1344 96 (by decide) (by decide) p ⟨h, inSave⟩)).trans (sign.saved p inSave))
  obtain ⟨leave, returned⟩ := exit_call_traced c .success point.cursor point.context keepSaved
  have xUnchanged := words_of_same_cells (xArea c.cpu) (local_valid c 1136 48 (by decide)) (Nat.le_refl 48)
    (fun p h => corrected.frame p
      (fun hit => local_disjoint c 1136 48 1184 48 (by decide) (by decide) p ⟨h, hit⟩)
      (fun hit => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p ⟨h, hit⟩))
  rw [point.cursor.pc, point.cursor.stack] at leave
  refine ⟨_, emit.append leave, ⟨returned.value, returned.pc, returned.stack, returned.saved, returned.live, ?_, ?_, ?_, ?_⟩⟩
  · rw [returned.memory, point.x, xUnchanged, sign.xBytes]
  · rw [returned.memory, point.y, corrected.yBytes]
  · rw [returned.memory, point.z]
  · intro p outside frameAway
    rw [returned.memory]
    refine (point.preserved p frameAway (fun h => outside (local_inside c 1232 48 (by decide) h))).trans ?_
    exact (corrected.frame p (fun h => outside (local_inside c 1184 48 (by decide) h))
      (fun h => outside (local_inside c 1280 48 (by decide) h))).trans (sign.frame p outside)

theorem paired_finite_finish {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t chosenA chosenB : State} {x : FieldElement} {root : Nat}
    (signA : ThroughSign base a.cpu s x root) (signB : ThroughSign base b.cpu t x root)
    (rootA : ChosenRoot base a.cpu s chosenA root) (rootB : ChosenRoot base b.cpu t chosenB root) :
    ∃ outA outB trace, trace.length = 38 ∧
      LinkedExecution (imageAt base) chosenA trace outA ∧ LinkedExecution (imageAt base) chosenB trace outB ∧
      FiniteResult a outA x root ∧ FiniteResult b outB x root := by
  obtain ⟨outA, runA, resultA⟩ := finish_finite a signA rootA
  obtain ⟨outB, runB, resultB⟩ := finish_finite b signB rootB
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) same.stack
  have dest : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 := same.outputAddress
  have trace : finiteFinishEvents base a.cpu = finiteFinishEvents base b.cpu := by
    simp only [finiteFinishEvents, finiteStoreEvents, work, dest, same.returnAddress]
  refine ⟨outA, outB, _, ?_, runA, trace.symm ▸ runB, resultA, resultB⟩
  rfl

theorem paired_accept_finite {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} {root : Nat} (decoded : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x)
    (accepted : rootReference x = some root) :
    ∃ outA outB events,
      events.length ≤ 1533 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length +
        Crypto.BlsFpSqrt.ARM64.Standard.instructionBound + Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode.length ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      FiniteResult a outA x root ∧ FiniteResult b outB x root := by
  obtain ⟨_, _, head, bound, runA, runB, s, t, signA, signB, rootA, rootB⟩ :=
    paired_through_select a b same compressed finite decoded accepted
  obtain ⟨outA, outB, tail, count, finishA, finishB, resultA, resultB⟩ :=
    paired_finite_finish a b same signA signB rootA rootB
  refine ⟨outA, outB, _, ?_, runA.append finishA, runB.append finishB, resultA, resultB⟩
  rw [List.length_append, count]
  omega

end Crypto.BlsG1Uncompress.ARM64
