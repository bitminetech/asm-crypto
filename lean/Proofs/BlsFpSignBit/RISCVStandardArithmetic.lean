import Proofs.BlsFpSignBit.RISCVStandardCode
import Proofs.BlsFpSignBit.Arithmetic
import Proofs.BlsFpMul.RISCVExit
import Proofs.BlsFpSub.WordBridge
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Word)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpNeg (Words subLimbs modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub)

def inputs (s : CPU) : Words := ⟨s.reg 12, s.reg 13, s.reg 14, s.reg 15, s.reg 16, s.reg 17⟩
def differences (s : CPU) : Words := ⟨s.reg 18, s.reg 19, s.reg 20, s.reg 21, s.reg 22, s.reg 23⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem difference_effect (s : CPU) (clear : s.reg 5#5 = 0#64) :
    let value := subLimbs (readLimbs s.mem (s.reg 29#5)) (inputs s)
    let out := execute difference s
    differences out = value.1 ∧ out.reg 5#5 = flagWord value.2 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 144#64 ∧ inputs out = inputs s ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [difference, differenceRegs, inputRegs, subtractLimb, execute, scalar, Op.step,
    List.zipIdx, List.zipIdxTR, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, differences, inputs, readLimbs, subLimbs,
    clear, ← Crypto.BlsFpSub.subWord_agrees, BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem compare_effect (s : CPU) (clear : s.reg 5#5 = 0#64) :
    let out := execute compare s
    out.reg 5#5 = flagWord (subLimbs (differences s) (inputs s)).2 ∧
      out.mem = s.mem ∧ out.pc = s.pc + 96#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [compare, differenceRegs, inputRegs, compareLimb, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    differences, inputs, subLimbs, clear, ← Crypto.BlsFpSub.subWord_agrees,
    BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, true_and]

end Crypto.BlsFpSignBit.RISCV64.StandardCall
