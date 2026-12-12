import Proofs.KzgFrPow.ARMCode
import Proofs.KzgFrInverse.Scalar
import Proofs.Poly1305.ARM64Linked

namespace Crypto.Kzg.FrPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.Kzg.FrMul.ARM64 (code Operands serial_effect stack_preserved)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open Crypto.P256.ModAdd (Words)

abbrev Word64 := BitVec 64

def Product.prepared (site : Product) (s : Arm64.State) : Arm64.State :=
  runDecoded site.prepare s

def Product.callee (site : Product) (s : Arm64.State) : Arm64.State :=
  execute site.call (site.prepared s)

theorem Product.prepare_effect (site : Product) (s : Arm64.State) :
    let out := site.prepared s
    out.readReg64 .x0 = s.sp + site.leftOffset.zeroExtend 64 ∧
      out.readReg64 .x1 = s.sp + site.rightOffset.zeroExtend 64 ∧
      out.readReg64 .x2 = s.sp + site.outputOffset.zeroExtend 64 ∧
      out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status := by
  cases site <;>
    simp (config := {decide := true}) [Product.prepared, Product.prepare, Product.leftOffset, Product.rightOffset, Product.outputOffset,
      runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.RegFile.read,
      Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem Product.enter (site : Product) (s : Arm64.State) (base : Word64)
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) :
    (site.callee s).pc = base + BitVec.ofInt 64 arm64MultiplyDelta ∧
      (site.callee s).readReg64 .lr = s.pc + 16#64 ∧
      (site.callee s).readReg64 .x0 = s.sp + site.leftOffset.zeroExtend 64 ∧
      (site.callee s).readReg64 .x1 = s.sp + site.rightOffset.zeroExtend 64 ∧
      (site.callee s).readReg64 .x2 = s.sp + site.outputOffset.zeroExtend 64 ∧
      (site.callee s).mem = s.mem ∧ (site.callee s).sp = s.sp ∧ (site.callee s).status = s.status := by
  have p := site.prepare_effect s
  dsimp only at p
  rcases p with ⟨x0, x1, x2, next, sp, mem, live⟩
  have squareTarget : BitVec.ofNat 64 0x7c + (12#64 + BitVec.ofInt 64 (arm64MultiplyDelta - 0x88)) =
      BitVec.ofInt 64 arm64MultiplyDelta := by decide +kernel
  have multiplyTarget : BitVec.ofNat 64 0x9c + (12#64 + BitVec.ofInt 64 (arm64MultiplyDelta - 0xa8)) =
      BitVec.ofInt 64 arm64MultiplyDelta := by decide +kernel
  cases site <;> (
    simp only [Product.callee, Product.call, Product.prepareOffset, call_state,
      reg_set_pc, BitVec.add_assoc]
    exact ⟨by
      rw [next, pc, BitVec.add_assoc, BitVec.add_assoc]
      simp only [Arm64.State.setPC, Product.prepareOffset, BitVec.add_assoc]
      first | exact congrArg (base + ·) squareTarget | exact congrArg (base + ·) multiplyTarget,
      by rw [show (((Product.prepared _ s).writeReg64 .lr _).readReg64 .lr) =
        (Product.prepared _ s).pc + 4#64 from rfl, next, BitVec.add_assoc]; rfl,
      x0, x1, x2, mem, sp, live⟩)

theorem Product.keeps_saved (site : Product) (s : Arm64.State)
    (r : Fin 3) :
    ((site.callee s).readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val)))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) := by
  let index := BitVec.ofNat 5 (19 + r.val)
  have saved : nativeSaved index.toNat = true := by
    have h : ∀ n : Fin 3, nativeSaved (BitVec.ofNat 5 (19 + n.val)).toNat = true := by decide +kernel
    exact h r
  have frame : RegisterFrame nativeSaved s (site.prepared s) := by
    apply decoded_register_frame
    cases site <;> decide +kernel
  have keeps (d : Word64) : (execute (.bl d) (site.prepared s)).readReg64 (.gpr index) =
      (site.prepared s).readReg64 (.gpr index) := by
    have ne : index ≠ 30#5 := by
      have h : ∀ n : Fin 3, BitVec.ofNat 5 (19 + n.val) ≠ 30#5 := by decide +kernel
      exact h r
    rw [call_state, reg_set_pc, Arm64.Reg.lr, reg_write_gpr]
    by_cases zero : index = 31#5 <;> simp [ne, zero, Arm64.State.readReg64, Arm64.RegFile.read]
  exact (by cases site <;> exact keeps _ :
    (site.callee s).readReg64 (.gpr index) = (site.prepared s).readReg64 (.gpr index)).trans
      (frame.regs index saved)

def Product.result (site : Product) (s : Arm64.State) : Arm64.State :=
  runDecoded code (site.callee s)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem Product.product_frame (site : Product) (s : Arm64.State) :
    RegisterFrame nativeSaved (site.callee s) (site.result s) := by
  apply decoded_register_frame
  decide +kernel

theorem Product.serial_product (site : Product) (s : Arm64.State) (base : Word64)
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (can : Operands (site.callee s)) :
    ∃ words : Words,
      (site.result s).mem = writeLimbs s.mem (s.sp + site.outputOffset.zeroExtend 64) words ∧
      words.value = Crypto.Kzg.FrMul.referenceValue (readLimbs s.mem (s.sp + site.leftOffset.zeroExtend 64)).value
        (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value ∧
      (site.result s).pc = s.pc + 16#64 ∧
      (site.result s).status = s.status ∧ (site.result s).sp = s.sp ∧
      (site.result s).readReg64 .x0 = 0 ∧
      ∀ r : Fin 3, (site.result s).readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) =
        s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) := by
  rcases site.enter s base pc with ⟨_, link, left, right, dst, mem, sp, status⟩
  obtain ⟨words, wrote, value, ret, live, success⟩ := serial_effect _ can
  have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  have rightBound : Crypto.Kzg.FrMul.referenceValue (readLimbs s.mem (s.sp + site.leftOffset.zeroExtend 64)).value
      (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value < 256 ^ 32 := by
    have lt := Nat.mod_lt
      ((readLimbs s.mem (s.sp + site.leftOffset.zeroExtend 64)).value * (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value *
        Crypto.Kzg.FrMul.radixInverse) (by decide : 0 < Crypto.Kzg.FrSub.modulus)
    exact lt.trans (by decide +kernel)
  refine ⟨words, ?_, ?_, ret.trans link, live.trans status, (stack_preserved _).trans sp, success, ?_⟩
  · simpa only [mem, dst] using wrote
  · rw [Crypto.Kzg.FrMul.referenceBytes, decode, decode, mem, left, right] at value
    have decoded := congrArg ofLE value
    rwa [decode, ofLE_toLE, Nat.mod_eq_of_lt rightBound] at decoded
  · intro r
    have h : ∀ n : Fin 3, nativeSaved (BitVec.ofNat 5 (19 + n.val)).toNat = true := by decide +kernel
    exact ((site.product_frame s).regs _ (h r)).trans (site.keeps_saved s r)

end Crypto.Kzg.FrPow.ARM64
