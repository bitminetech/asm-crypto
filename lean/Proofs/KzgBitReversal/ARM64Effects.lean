import Proofs.KzgBitReversal.ARM64Code
import Proofs.KzgBitReversal.IndexWords
import Proofs.ARM64.ImportedArithmetic
import Proofs.ARM64.ImportedZeroPad
import Proofs.KzgBitReversal.ARM64BitOps

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub carry64_sub_ge)

abbrev Word := BitVec 64

private theorem clz_plus_one (k : Nat) (nonzero : 0 < k) (fits : k < 64) :
    (BitVec.ofNat 64 (2 ^ k)).clz + 1#64 = BitVec.ofNat 64 (64 - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_one, pow_word_clz k fits]
  omega

theorem skip_effect (s : Arm64.State) :
    let out := runDecoded [zeroSize] s
    out.pc = (if s.readReg64 .x2 = 0#64 then s.pc + 88 else s.pc + 4) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp only [runDecoded, zeroSize, Arm64.execInstWithSvc, Arm64.State.readReg]
  by_cases zero : s.readReg64 .x2 = 0#64 <;> simp [zero, Arm64.State.setPC, Arm64.State.advancePC]

set_option maxRecDepth 8192 in
theorem setup_effect (s : Arm64.State) (k : Nat) (nonzero : 0 < k) (fits : k < 64)
    (length : s.readReg64 .x1 = BitVec.ofNat 64 (2 ^ k)) :
    let out := runDecoded setup s
    out.readReg64 .x9 = BitVec.ofNat 64 (64 - k) ∧ out.readReg64 .x10 = 0#64 ∧
      out.pc = s.pc + 12 ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have length' : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (2 ^ k) := length
  simp (config := {decide := true}) [setup, runDecoded, Arm64.execInstWithSvc,
    Arm64.execDataProc1, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.lr, BitVec.add_assoc, addWithCarry64_add,
    ofNat_countLeadingZeros64, length', clz_plus_one k nonzero fits]

set_option maxRecDepth 8192 in
theorem index_effect (s : Arm64.State) (k : Nat) (nonzero : 0 < k) (fits : k < 64)
    (i : Index k) (counter : s.readReg64 .x10 = BitVec.ofNat 64 i.val)
    (shift : s.readReg64 .x9 = BitVec.ofNat 64 (64 - k)) :
    let out := runDecoded indexPair s
    out.readReg64 .x11 = BitVec.ofNat 64 (reversed k i).val ∧
      out.pc = (if i.val < (reversed k i).val then s.pc + 16 else s.pc + 60) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .x9 = s.readReg64 .x9 ∧
      out.readReg64 .x10 = s.readReg64 .x10 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have iFits : i.val < 2 ^ 64 := i.isLt.trans (Nat.pow_lt_pow_right (by decide) fits)
  have jFits : (reversed k i).val < 2 ^ 64 :=
    (reversed k i).isLt.trans (Nat.pow_lt_pow_right (by decide) fits)
  change i.val < 18446744073709551616 at iFits
  change (reversed k i).val < 18446744073709551616 at jFits
  have counter' : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 i.val := counter
  have shift' : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (64 - k) := shift
  have reversedReg : (BitVec.ofNat 64 i.val).reverse >>> ((64 - k) % 64) =
      BitVec.ofNat 64 (reversed k i).val := by
    rw [Nat.mod_eq_of_lt (by omega : 64 - k < 64), reverse_word k (by omega)]

  simp (config := {decide := true}) [indexPair, runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc1,
    Arm64.execDataProc2, Arm64.execAddSubShift, Arm64.ConditionHolds, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.lr,
    reverseBits_eq_reverse, Arm64.shiftVal, Arm64.shift64, counter', shift', reversedReg,
    carry64_sub_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFits,
    Nat.mod_eq_of_lt jFits, BitVec.add_assoc]
  split <;> simp_all (config := {decide := true}) [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.shift64, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem addresses_effect (s : Arm64.State) :
    let out := runDecoded addresses s
    out.readReg64 .x12 = s.readReg64 .x0 + s.readReg64 .x10 * s.readReg64 .x2 ∧
      out.readReg64 .x13 = s.readReg64 .x0 + s.readReg64 .x11 * s.readReg64 .x2 ∧
      out.readReg64 .x14 = s.readReg64 .x2 ∧ out.pc = s.pc + 20 ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .x9 = s.readReg64 .x9 ∧
      out.readReg64 .x10 = s.readReg64 .x10 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [addresses, runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc3,
    Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc,
    addWithCarry64_add, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.lr]

def exchanged (m : Arm64.Memory) (a b : Word) : Arm64.Memory :=
  (((m.write64 a (m.read64 b)).write64 (a + 8) (m.read64 (b + 8))).write64 b
    (m.read64 a)).write64 (b + 8) (m.read64 (a + 8))

private theorem zero_after_sub (x y : Word) :
    (Arm64.AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
  change ((Arm64.AddWithCarry64 x (~~~y) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  simp [BitVec.sub_eq_iff_eq_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem exchange_effect (s : Arm64.State)
    (ra : s.mem.canRead (s.readReg64 .x12) 8 = true)
    (raHi : s.mem.canRead (s.readReg64 .x12 + 8) 8 = true)
    (rb : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (rbHi : s.mem.canRead (s.readReg64 .x13 + 8) 8 = true)
    (wa : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (waHi : s.mem.canWrite (s.readReg64 .x12 + 8) 8 = true)
    (wb : s.mem.canWrite (s.readReg64 .x13) 8 = true)
    (wbHi : s.mem.canWrite (s.readReg64 .x13 + 8) 8 = true) :
    let out := runDecoded exchange s
    out.mem = exchanged s.mem (s.readReg64 .x12) (s.readReg64 .x13) ∧
    out.readReg64 .x12 = s.readReg64 .x12 + 16 ∧ out.readReg64 .x13 = s.readReg64 .x13 + 16 ∧
    out.readReg64 .x14 = s.readReg64 .x14 - 16 ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.pc = (if s.readReg64 .x14 = 16#64 then s.pc + 24 else s.pc) ∧
    out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
    out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .x9 = s.readReg64 .x9 ∧
    out.readReg64 .x10 = s.readReg64 .x10 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [Arm64.Reg.x12, Arm64.Reg.x13] at ra raHi rb rbHi wa waHi wb wbHi
  have done (x : Word) :
      (Arm64.AddWithCarry64 x (18446744073709551599#64) true).2.z = (x == 16#64) :=
    zero_after_sub x 16#64
  have subtract (x : Word) : (Arm64.AddWithCarry64 x (18446744073709551599#64) true).1 = x - 16 :=
    addWithCarry64_sub x 16
  by_cases final : s.readReg64 (.gpr 14#5) = 16#64 <;>
    simp (config := {decide := true}) [exchange, exchanged, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.writeReg, Arm64.State.readReg, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
    BitVec.add_assoc, subtract, done, final, ra, raHi, rb, rbHi, wa, waHi, wb, wbHi]
  all_goals simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.lr, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem advance_effect (s : Arm64.State) :
    let out := runDecoded advance s
    out.readReg64 .x10 = s.readReg64 .x10 + 1 ∧
      out.pc = (if (s.readReg64 .x10 + 1#64).toNat < (s.readReg64 .x1).toNat
        then s.pc - 60 else s.pc + 12) ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧
      out.readReg64 .x1 = s.readReg64 .x1 ∧ out.readReg64 .x2 = s.readReg64 .x2 ∧
      out.readReg64 .x9 = s.readReg64 .x9 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [advance, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.execAddSubShift, Arm64.ConditionHolds, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.lr, carry64_sub_ge, addWithCarry64_add, Arm64.shiftVal,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]
  split <;> simp_all (config := {decide := true}) [Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.shift64, BitVec.add_assoc]

end Crypto.KzgBitReversal.ARM64
