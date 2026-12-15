import Proofs.Secp256k1PointMul.ARMSelectRound

namespace Crypto.Secp256k1.PointMul.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)

def selectTrace (pc sp : BitVec 64) (i : Fin 12) : List InstructionObservation :=
  let l := sp + wordOffset i.val
  let r := sp + (wordOffset i.val + 96#64)
  [⟨pc, pc + 4#64, sp, sp, [⟨false, l, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, r, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, l, 8⟩]⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, []⟩,
    ⟨pc + 32#64, pc + (if i.val + 1 < 12 then 0#64 else 36#64), sp, sp, []⟩]

private theorem indexBump (i : Fin 12) : wordOffset i.val + 8#64 = wordOffset (i.val + 1) := by
  unfold wordOffset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem selectFlag (i : Fin 12) :
    Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551519#64 true).2 =
      decide (i.val + 1 < 12) := by revert i; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem selectWord_observes (s : Arm64.State) (i : Fin 12) (ready : SelectGrant s)
    (cursor : s.readReg64 .x9 = wordOffset i.val)
    (ptr : s.readReg64 .x11 = s.sp + 96#64) :
    decodedEvents selectCode s = selectTrace s.pc s.sp i := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold Arm64.State.spAligned at aligned
  have idx : s.regs.regs 9#5 = wordOffset i.val := cursor
  have addr : s.regs.regs 11#5 = s.sp + 96#64 := ptr
  simp (config := {decide := true}) [selectAddress, selectOther, Arm64.State.readReg64, Arm64.RegFile.read,
    idx, addr, BitVec.add_assoc, BitVec.add_comm (96#64)] at left right write
  by_cases more : i.val + 1 < 12 <;>
    simp (config := {decide := true}) [decodedEvents, selectTrace, instructionObservation, dataAccesses,
      selectCode, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.State.spAligned, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setMem, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.MemWidth.bytes,
      addWithCarry64_add, aligned, left, right, write, idx, addr, indexBump, selectFlag, more, BitVec.add_assoc, BitVec.add_comm (96#64)]

theorem selectWord_public {s t : Arm64.State} {i : Fin 12}
    (left : SelectGrant s) (right : SelectGrant t)
    (si : s.readReg64 .x9 = wordOffset i.val) (ti : t.readReg64 .x9 = wordOffset i.val)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (ls : s.readReg64 .x11 = s.sp + 96#64) (rs : t.readReg64 .x11 = t.sp + 96#64) :
    decodedEvents selectCode s = decodedEvents selectCode t := by
  rw [selectWord_observes s i left si ls, selectWord_observes t i right ti rs, pc, stack]

theorem select_pair {s t : Arm64.State} {b c : Bool}
    (sReady : SelectInput s b) (tReady : SelectInput t c) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (n : Nat) (fits : n ≤ 12) : selectEvents s n = selectEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 12 := ⟨n, by omega⟩
    have lane {u : Arm64.State} {p : Bool} (ready : SelectInput u p) :
        SelectGrant (selectPrefix u n) := by
      let mid := selectPrefix u n
      have e := selectPrefix_effect u p ready n (by omega)
      have first : selectAddress mid = u.sp + wordOffset i.val := by
        rw [selectAddress, e.stack, e.cursor]
      have last : selectOther mid = u.sp + (wordOffset i.val + 96#64) := by
        rw [selectOther, e.alternate, ready.alternate, e.cursor, BitVec.add_assoc,
          BitVec.add_comm (96#64)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (mid.sp &&& 15#64 == 0#64) = true
        rw [e.stack]
        exact ready.aligned
      · rw [first, e.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.readable i)
      · rw [last, e.memory]
        exact writeWords_canRead _ _ _ _ _ _ (ready.right i)
      · rw [first, e.memory, writeWords_canWrite]
        exact ready.write i
    have a := selectPrefix_effect s b sReady n (by omega)
    have d := selectPrefix_effect t c tReady n (by omega)
    have atPC := a.pc.trans ((congrArg (fun q => q + (if n < 12 then 0#64 else 36#64)) pc).trans d.pc.symm)
    have atSP := a.stack.trans (stack.trans d.stack.symm)
    have lhs : (selectPrefix s n).readReg64 .x11 = (selectPrefix s n).sp + 96#64 := by
      rw [a.alternate, sReady.alternate, a.stack]
    have rhs : (selectPrefix t n).readReg64 .x11 = (selectPrefix t n).sp + 96#64 := by
      rw [d.alternate, tReady.alternate, d.stack]
    rw [selectEvents, selectEvents, ih (by omega)]
    exact congrArg (List.append (selectEvents t n)) (selectWord_public (i := i) (lane sReady) (lane tReady)
      a.cursor d.cursor atPC atSP lhs rhs)

end Crypto.Secp256k1.PointMul.ARM64
