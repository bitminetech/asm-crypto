import Proofs.Ed25519PublicKey.RISCV64PublicKeySail
import Proofs.Ed25519PublicKey.RISCV64EncodeReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64

private theorem expandArgs (s : CPU) :
    let call := execute publicKeyExpandCall s
    call.reg 8#5 = s.reg 11#5 ∧ call.reg 10#5 = s.reg 2#5 ∧ call.reg 11#5 = s.reg 10#5 ∧ call.mem = s.mem := by
  simp (config := {decide := true}) [execute, publicKeyExpandCall, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance]

theorem publicKeyExpand_callArgs (s : CPU) :
    let call := publicKeyExpandEntry s
    call.reg 8#5 = s.reg 11#5 ∧ call.reg 10#5 = reservedStack s 192 ∧ call.reg 11#5 = s.reg 10#5 := by
  have actual := expandArgs (publicKeySaved s)
  have saved := (caller_enter_execution s 192).1
  have same (r : Crypto.RISCV64.Reg) : (publicKeySaved s).reg r = (s.put 2#5 (reservedStack s 192)).reg r := by
    unfold CPU.reg
    rw [show (publicKeySaved s).regs = _ from saved]
  refine ⟨actual.1.trans ((same _).trans ?_), actual.2.1.trans ((same _).trans ?_),
    actual.2.2.1.trans ((same _).trans ?_)⟩ <;>
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

private theorem multiplyArgs (s : CPU) :
    let call := execute publicKeyMultiplyCall s
    call.reg 10#5 = s.reg 2#5 + 64#64 ∧ call.reg 11#5 = s.reg 2#5 ∧
      call.reg 12#5 = s.pc + 6410#64 ∧ call.mem = s.mem := by
  simp (config := {decide := true}) [execute, publicKeyMultiplyCall, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem publicKeyMultiply_callArgs (s : CPU) :
    let call := publicKeyMultiplyEntry s
    let before := publicKeyExpanded s
    call.reg 10#5 = before.reg 2#5 + 64#64 ∧ call.reg 11#5 = before.reg 2#5 ∧
      call.reg 12#5 = before.pc + 6410#64 ∧ call.mem = before.mem := multiplyArgs (publicKeyExpanded s)

private theorem encodeArgs (s : CPU) :
    let call := execute publicKeyEncodeCall s
    call.reg 10#5 = s.reg 8#5 ∧ call.reg 11#5 = s.reg 2#5 + 64#64 ∧ call.mem = s.mem := by
  simp (config := {decide := true}) [execute, publicKeyEncodeCall, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance]

theorem publicKeyEncode_callArgs (s : CPU) :
    let call := publicKeyEncodeEntry s
    let before := publicKeyMultiplied s
    call.reg 10#5 = before.reg 8#5 ∧ call.reg 11#5 = before.reg 2#5 + 64#64 ∧ call.mem = before.mem :=
  encodeArgs (publicKeyMultiplied s)

attribute [local irreducible] execute mulReturned expandReturned

set_option maxRecDepth 8192 in
theorem publicKeyScalar_argument (s : CPU) (restored : (publicKeyExpanded s).reg 2#5 = reservedStack s 192)
    (j : Fin 32) :
    (publicKeyMultiplyEntry s).mem.read8 ((publicKeyMultiplyEntry s).reg 11#5 + BitVec.ofNat 64 j.val) =
      (publicKeyExpanded s).mem.read8 ((publicKeyExpandEntry s).reg 10#5 + BitVec.ofNat 64 j.val) := by
  have expand := publicKeyExpand_callArgs s
  have multiply := publicKeyMultiply_callArgs s
  rw [multiply.2.2.2, multiply.2.1, restored, expand.2.1]

set_option maxRecDepth 8192 in
theorem publicKeyPoint_argument (s : CPU) (restored : (publicKeyMultiplied s).reg 2#5 = (publicKeyExpanded s).reg 2#5) :
    encodingPoint (publicKeyEncodeEntry s) = pointAt (publicKeyMultiplied s) ((publicKeyMultiplyEntry s).reg 10#5) := by
  have enc := publicKeyEncode_callArgs s
  have mul := publicKeyMultiply_callArgs s
  unfold encodingPoint
  rw [enc.2.1, mul.1, restored]
  apply pointAt_agrees
  intro i
  exact congrArg (fun m : Arm64.Memory => m.cells ((publicKeyExpanded s).reg 2#5 + 64#64 + BitVec.ofNat 64 i.val)) enc.2.2

end Crypto.Ed25519.PublicKey.RISCV64
