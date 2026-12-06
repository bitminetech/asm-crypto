import Proofs.BlsFp2Inverse.ARMBodyPublic
import Proofs.BlsFp2Inverse.ARMFramePublic

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

def instructionBound : Nat := bodyBound + 11

theorem paired {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ outS outT trace, trace.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu trace outS ∧ LinkedExecution (imageAt base) d.cpu trace outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  obtain ⟨enterS, capturedS, contextS⟩ := start_with_trace c
  obtain ⟨enterT, capturedT, contextT⟩ := start_with_trace d
  have pcS : (captured c.cpu).pc = base + BitVec.ofNat 64 (setupOffset .squareReal) := by
    rw [capturedS.pc, c.pc]; rfl
  have pcT : (captured d.cpu).pc = base + BitVec.ofNat 64 (setupOffset .squareReal) := by
    rw [capturedT.pc, d.pc]; rfl
  have locationS : Location c .squareReal (captured c.cpu) :=
    ⟨captured_pointers capturedS, contextS, pcS, capturedS.live.trans c.live⟩
  have locationT : Location d .squareReal (captured d.cpu) :=
    ⟨captured_pointers capturedT, contextT, pcT, capturedT.live.trans d.live⟩
  obtain ⟨leftS, rightS⟩ := initial_values c capturedS
  obtain ⟨leftT, rightT⟩ := initial_values d capturedT
  obtain ⟨canonSL, canonSR⟩ := canonical_input c
  obtain ⟨canonTL, canonTR⟩ := canonical_input d
  obtain ⟨u, v, _, limit, bodyS, bodyT, resultS, resultT⟩ := body_pair same locationS locationT
    (leftS.symm ▸ canonSL) (rightS.symm ▸ canonSR) (leftT.symm ▸ canonTL) (rightT.symm ▸ canonTR)
  have lrS := saved_word_after_body c capturedS resultS.pointers resultS.memory (1 : Fin 4)
  have lrT := saved_word_after_body d capturedT resultT.pointers resultT.memory (1 : Fin 4)
  have leaveS := return_with_trace c resultS.pointers resultS.context resultS.pc resultS.live lrS
  have leaveT := return_with_trace d resultT.pointers resultT.context resultT.pc resultT.live lrT
  have firstEq : frameEnterEvents base c.cpu.sp = frameEnterEvents base d.cpu.sp := by rw [same.sp]
  have lastEq : frameLeaveEvents (base + 128#64) (layout c.cpu).temporary (c.cpu.readReg64 .lr) =
      frameLeaveEvents (base + 128#64) (layout d.cpu).temporary (d.cpu.readReg64 .lr) := by
    rw [same.layout, same.link]
  rw [← firstEq] at enterT
  rw [← lastEq] at leaveT
  refine ⟨returned u, returned v, _, ?_, enterS.append (bodyS.append leaveS), enterT.append (bodyT.append leaveT),
    result_after_body c capturedS resultS.pointers resultS.live resultS.kept resultS.memory,
    result_after_body d capturedT resultT.pointers resultT.live resultT.kept resultT.memory⟩
  have early : (frameEnterEvents base c.cpu.sp).length = 6 := rfl
  have late : (frameLeaveEvents (base + 128#64) (layout c.cpu).temporary (c.cpu.readReg64 .lr)).length = 5 := rfl
  simp only [List.length_append, early, late, instructionBound]
  omega

end Crypto.BlsFp2Inverse.ARM64
