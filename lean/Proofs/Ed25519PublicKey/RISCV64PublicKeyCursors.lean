import Proofs.Ed25519PublicKey.RISCV64CalleeABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64

private theorem expand_link (s : CPU) :
    (execute publicKeyExpandCall s).pc = s.pc + 852#64 ∧
    (execute publicKeyExpandCall s).reg 1#5 = s.pc + 10#64 := by
  simp (config := {decide := true}) [execute, publicKeyExpandCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem multiply_link (s : CPU) :
    (execute publicKeyMultiplyCall s).pc = s.pc + 2698#64 ∧
    (execute publicKeyMultiplyCall s).reg 1#5 = s.pc + 16#64 := by
  simp (config := {decide := true}) [execute, publicKeyMultiplyCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem encode_link (s : CPU) :
    (execute publicKeyEncodeCall s).pc = s.pc + 3882#64 ∧
    (execute publicKeyEncodeCall s).reg 1#5 = s.pc + 8#64 := by
  simp (config := {decide := true}) [execute, publicKeyEncodeCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem top_saved (s : CPU) : (publicKeySaved s).pc = s.pc + 28#64 :=
  (caller_enter_execution s 192).2.1

theorem top_expand (s : CPU) :
    (publicKeyExpandEntry s).pc = (publicKeySaved s).pc + 852#64 ∧
    (publicKeyExpandEntry s).reg 1#5 = (publicKeySaved s).pc + 10#64 :=
  expand_link (publicKeySaved s)

theorem top_multiply (s : CPU) :
    (publicKeyMultiplyEntry s).pc = (publicKeyExpanded s).pc + 2698#64 ∧
    (publicKeyMultiplyEntry s).reg 1#5 = (publicKeyExpanded s).pc + 16#64 :=
  multiply_link (publicKeyExpanded s)

theorem top_encode (s : CPU) :
    (publicKeyEncodeEntry s).pc = (publicKeyMultiplied s).pc + 3882#64 ∧
    (publicKeyEncodeEntry s).reg 1#5 = (publicKeyMultiplied s).pc + 8#64 :=
  encode_link (publicKeyMultiplied s)

structure PublicKeyCursors (s : CPU) : Prop where
  saved : (publicKeySaved s).pc = s.pc + 28#64
  toExpand : (publicKeyExpandEntry s).pc = s.pc + 880#64
  fromExpand : (publicKeyExpanded s).pc = s.pc + 38#64
  toMultiply : (publicKeyMultiplyEntry s).pc = s.pc + 2736#64
  fromMultiply : (publicKeyMultiplied s).pc = s.pc + 54#64
  toEncode : (publicKeyEncodeEntry s).pc = s.pc + 3936#64
  fromEncode : (publicKeyEncoded s).pc = s.pc + 62#64

attribute [local irreducible] publicKeySaved publicKeyExpanded publicKeyMultiplied publicKeyEncoded publicKeyExpandEntry
  publicKeyMultiplyEntry publicKeyEncodeEntry

theorem publicKey_afterExpand (s : CPU)
    (returned : (publicKeyExpanded s).pc = (publicKeyExpandEntry s).reg 1#5) :
    (publicKeyExpanded s).pc = s.pc + 38#64 := by
  rw [returned, (top_expand s).2, top_saved, BitVec.add_assoc]
  rfl

theorem publicKey_multiplyLink (s : CPU)
    (returned : (publicKeyExpanded s).pc = (publicKeyExpandEntry s).reg 1#5) :
    (publicKeyMultiplyEntry s).reg 1#5 = s.pc + 54#64 := by
  rw [(top_multiply s).2, publicKey_afterExpand s returned, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem publicKey_cursors (s : CPU)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (multiplied : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s))
    (encoded : (publicKeyEncoded s).pc = (publicKeyEncodeEntry s).reg 1#5) :
    PublicKeyCursors s := by
  have saved := top_saved s
  have a := (top_expand s).1
  obtain ⟨b, bReturn⟩ := top_multiply s
  obtain ⟨c, cReturn⟩ := top_encode s
  have ar := publicKey_afterExpand s expanded.returns
  have br : (publicKeyMultiplied s).pc = s.pc + 54#64 := by
    rw [multiplied.returns, bReturn, ar, BitVec.add_assoc]
    rfl
  refine ⟨saved, ?_, ar, ?_, br, ?_, ?_⟩
  · rw [a, saved, BitVec.add_assoc]; rfl
  · rw [b, ar, BitVec.add_assoc]; rfl
  · rw [c, br, BitVec.add_assoc]; rfl
  · rw [encoded, cReturn, br, BitVec.add_assoc]; rfl

end Crypto.Ed25519.PublicKey.RISCV64
