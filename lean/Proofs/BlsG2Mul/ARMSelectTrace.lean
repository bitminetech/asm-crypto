import Proofs.BlsG2Mul.ARMSelectReplay

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def selectTrace (pc sp scratch point : BitVec 64) (i : Fin 36) : List InstructionObservation :=
  let l := scratch + offset i.val
  let r := point + offset i.val
  [⟨pc, pc + 4#64, sp, sp, [⟨false, l, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, r, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
   ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨true, l, 8⟩]⟩,
   ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
   ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
   ⟨pc + 28#64, pc + (if i.val + 1 ≠ 36 then 0#64 else 32#64), sp, sp, []⟩]

private theorem latchFlag (i : Fin 36) :
    ConditionHolds .NE (AddWithCarry64 (offset (i.val + 1)) 18446744073709551327#64 true).2 =
      decide (i.val + 1 ≠ 36) := by revert i; decide +kernel

private theorem latchZero (i : Fin 36) :
    (AddWithCarry64 (offset (i.val + 1)) 18446744073709551327#64 true).2.z =
      decide (i.val + 1 = 36) := by revert i; decide +kernel

theorem selectRound_observes (s : State) (bit : Bool) (i : Fin 36)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (cursor : s.readReg64 .x13 = offset i.val)
    (left : s.mem.canRead (dst s) 8 = true)
    (right : s.mem.canRead (src s) 8 = true)
    (write : s.mem.canWrite (dst s) 8 = true) :
    decodedEvents selectRoundCode s = selectTrace s.pc s.sp (s.readReg64 .x14) (s.readReg64 .x20) i := by
  have idx : s.regs.regs 13#5 = offset i.val := cursor
  have hb : s.regs.regs 10#5 = if bit then 1#64 else 0#64 := hbit
  simp (config := {decide := true}) [dst, src, State.readReg64, RegFile.read, idx] at left right write
  have more : (i.val + 1 ≠ 36) ↔ i.val ≠ 35 := by omega
  cases bit <;> by_cases last : i.val = 35
  all_goals simp only [last] at left right write idx
  all_goals simp (config := {decide := true}) [decodedEvents, selectTrace, instructionObservation, dataAccesses,
      selectRoundCode, selectWord, latchCode, execInstWithSvc, execLdr, execStr, execCondSelect,
      ConditionHolds, execAddSubImm, evalAddSub, evalAddrMode, extendVal, State.spAligned,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, MemWidth.bytes,
      addWithCarry64_add, left, right, write, idx, hb, offset_bump, latchZero, latchFlag, more, last, BitVec.add_assoc]

theorem selectSteps_public (s t : State) (b c : Bool)
    (sb : s.readReg64 .x10 = if b then 1#64 else 0#64)
    (tb : t.readReg64 .x10 = if c then 1#64 else 0#64)
    (si : s.readReg64 .x13 = offset 0) (ti : t.readReg64 .x13 = offset 0)
    (sa : ∀ j, j < 36 →
      s.mem.canRead (s.readReg64 .x14 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x14 + offset j) 8 = true)
    (ta : ∀ j, j < 36 →
      t.mem.canRead (t.readReg64 .x14 + offset j) 8 = true ∧
      t.mem.canRead (t.readReg64 .x20 + offset j) 8 = true ∧
      t.mem.canWrite (t.readReg64 .x14 + offset j) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (scratch : s.readReg64 .x14 = t.readReg64 .x14)
    (point : s.readReg64 .x20 = t.readReg64 .x20)
    (n : Nat) (bound : n ≤ 36) : selectEvents s n = selectEvents t n := by
  have saccess := selectSteps_access s b sb si sa
  have taccess := selectSteps_access t c tb ti ta
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < 36 := by omega
    let i : Fin 36 := ⟨n, lt⟩
    have sv := selectSteps_view s b sb si n (by omega) (fun j hj => saccess j (by omega))
    have tv := selectSteps_view t c tb ti n (by omega) (fun j hj => taccess j (by omega))
    have sgrant := saccess n lt
    have tgrant := taccess n lt
    have se := selectRound_observes (selectSteps s n) b i (sv.bitreg.trans sb) sv.cursor
      sgrant.1 sgrant.2.1 sgrant.2.2
    have te := selectRound_observes (selectSteps t n) c i (tv.bitreg.trans tb) tv.cursor
      tgrant.1 tgrant.2.1 tgrant.2.2
    rw [selectEvents, selectEvents, ih (by omega), se, te]
    rw [sv.pc, tv.pc, pc, sv.stack, tv.stack, sp, sv.scratch, tv.scratch, scratch,
      sv.point, tv.point, point]

#print axioms selectSteps_public
#print axioms selectRound_observes
end Crypto.BlsG2Mul.ARM64
