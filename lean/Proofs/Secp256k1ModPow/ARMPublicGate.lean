import Proofs.Secp256k1ModPow.ARMPublicProducts

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

private def bitLoadFlow : PublicFlow := [
  (.bitfield .W64 .UBFM .x9 .x22 6 63, [9#5, 20#5]),
  (.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3), [])]

private def shiftExponent : Arm64.Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x22

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem gate_trace {s t : Arm64.State} (pub : PublicLoop s t) (i : Fin 256)
    (a : Ready s) (b : Ready t) (sa : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (tb : t.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents (examineBit ++ [skip]) s = decodedEvents (examineBit ++ [skip]) t ∧
      branchTaken s = branchTaken t ∧ PublicLoop (branch s) (branch t) := by
  have ga := branch_effect s i a sa
  have gb := branch_effect t i b tb
  have decision := ga.tested.trans ((congrArg (fun n => n.testBit i.val) pub.bits).trans gb.tested.symm)
  have next : (branch s).pc = (branch t).pc := by rw [ga.pc, gb.pc, pub.pc, pub.bits]
  have exa : exponentValue (branch s) = exponentValue s := by rw [exponentValue, ga.memory, ga.regs.exponent]
  have exb : exponentValue (branch t) = exponentValue t := by rw [exponentValue, gb.memory, gb.regs.exponent]
  let loadS := runDecoded (operations bitLoadFlow) s
  let loadT := runDecoded (operations bitLoadFlow) t
  let shiftedS := runDecoded examineBit s
  let shiftedT := runDecoded examineBit t
  have inS : Inspected s shiftedS i := inspect_effect s i sa (exponent_read s i a.expReads)
  have inT : Inspected t shiftedT i := inspect_effect t i tb (exponent_read t i b.expReads)
  have loadLiveS : loadS.status = .Running := inS.status.trans liveS
  have loadLiveT : loadT.status = .Running := inT.status.trans liveT
  have known : PublicRegisters [20#5, 22#5] s t := by
    refine ⟨pub.pc, pub.stack, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> subst r
    · exact pub.exponent
    · exact pub.index
  obtain ⟨loads, common⟩ :=
    paired_flow bitLoadFlow known (fun h => by cases h) (by decide +kernel) loadLiveS loadLiveT
  have one : instructionObservation shiftExponent loadS = instructionObservation shiftExponent loadT := by
    change (⟨loadS.pc, loadS.pc + 4#64, loadS.sp, loadS.sp, []⟩ : InstructionObservation) =
      ⟨loadT.pc, loadT.pc + 4#64, loadT.sp, loadT.sp, []⟩
    rw [common.pc, common.stack]
  have two : instructionObservation skip shiftedS = instructionObservation skip shiftedT := by
    change (⟨shiftedS.pc, (branch s).pc, shiftedS.sp, (branch s).sp, []⟩ : InstructionObservation) =
      ⟨shiftedT.pc, (branch t).pc, shiftedT.sp, (branch t).sp, []⟩
    rw [inS.pc, inT.pc, pub.pc, next, inS.stack, inT.stack, pub.stack, ga.regs.stack, gb.regs.stack, pub.stack]
  refine ⟨?_, decision, pub.transfer ga.regs gb.regs next exa exb⟩
  have shape : examineBit ++ [skip] = (operations bitLoadFlow ++ [shiftExponent]) ++ [skip] := rfl
  rw [shape, decodedEvents_append, decodedEvents_append, decodedEvents_append, decodedEvents_append]
  change (decodedEvents (operations bitLoadFlow) s ++ [instructionObservation shiftExponent loadS]) ++
      [instructionObservation skip shiftedS] =
    (decodedEvents (operations bitLoadFlow) t ++ [instructionObservation shiftExponent loadT]) ++
      [instructionObservation skip shiftedT]
  rw [loads, one, two]

end Crypto.Secp256k1.ModPow.ARM64
