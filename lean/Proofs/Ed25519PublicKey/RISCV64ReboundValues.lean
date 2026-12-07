
import Proofs.Ed25519PublicKey.RISCV64BorrowedSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width BorrowAgreement)
open Crypto.ARM64.Imported (read8_write8)
open Crypto.RISCV64.SailPort (instructionBits)

/-- A narrow and a physically admitted view may carry different permission
metadata but represent the same architecture registers and byte values. -/
structure SameNativeValues (s t : CPU) : Prop where
  pc : s.pc = t.pc
  registers : s.regs = t.regs
  bytes : ∀ p, s.mem.read8 p = t.mem.read8 p

private theorem SameNativeValues.reg {s t : CPU} (same : SameNativeValues s t) (r : Crypto.RISCV64.Reg) :
    s.reg r = t.reg r := by unfold CPU.reg; rw [same.registers]

private theorem SameNativeValues.overlay {s t : CPU} (same : SameNativeValues s t) : t = s.write t.mem := by
  cases s
  cases t
  exact congrArg₂ (fun pc regs => CPU.mk pc regs _) same.pc.symm same.registers.symm

private theorem read32_agrees {s t : Arm64.Memory} (same : ∀ p, s.read8 p = t.read8 p) (p : Addr) :
    s.read32 p = t.read32 p := by simp only [Arm64.Memory.read32, same]

private theorem read64_agrees {s t : Arm64.Memory} (same : ∀ p, s.read8 p = t.read8 p) (p : Addr) :
    s.read64 p = t.read64 p := by simp only [Arm64.Memory.read64, same]

private theorem widthLoad (width : Width) {s t : Arm64.Memory} (same : ∀ a, s.read8 a = t.read8 a)
    (p : Addr) : width.load s p = width.load t p := by
  cases width <;> simp only [Width.load, same, read32_agrees same, read64_agrees same]

private theorem widthStore (width : Width) {s t : Arm64.Memory} (same : ∀ a, s.read8 a = t.read8 a)
    (p value a : Addr) : (width.store s p value).read8 a = (width.store t p value).read8 a := by
  cases width <;> simp only [Width.store, Arm64.Memory.write32, Arm64.Memory.write64, read8_write8, same]

private theorem SameNativeValues.asEmptyBorrow {s t : CPU} (same : SameNativeValues s t) :
    BorrowAgreement (fun _ => False) s t :=
  ⟨same.pc, same.registers, fun _ outside => False.elim outside⟩

theorem NativeOp.observations_agree {s t : CPU} (op : NativeOp) (same : SameNativeValues s t) :
    op.accesses s = op.accesses t :=
  op.accesses_agree same.asEmptyBorrow

theorem SameNativeValues.fetch {s t : CPU} (same : SameNativeValues s t) :
    instructionBits s.mem s.pc = instructionBits t.mem t.pc := by
  rw [← same.pc]
  simp only [instructionBits, Arm64.Memory.read16, Arm64.Memory.read32, same.bytes]

private theorem scalar_steps {s t : CPU} (same : SameNativeValues s t) (i : Instruction) :
    SameNativeValues (i.step s) (i.step t) := by
  rw [same.overlay]
  rcases i with ⟨op, size⟩
  cases op
  case load w d base off =>
    have loaded := widthLoad w same.bytes (s.reg base + off)
    change SameNativeValues ((s.advance size).put d (w.load s.mem (s.reg base + off)))
      (((s.write t.mem).advance size).put d (w.load t.mem (s.reg base + off)))
    rw [loaded]
    exact ⟨rfl, rfl, same.bytes⟩
  case store w src base off =>
    exact ⟨rfl, rfl, widthStore w same.bytes _ _⟩
  case branch =>
    simp only [Instruction.step, Crypto.RISCV64.reg_write]
    split <;> exact ⟨rfl, rfl, same.bytes⟩
  all_goals exact ⟨rfl, rfl, same.bytes⟩

private theorem hmac_steps {s t : CPU} (same : SameNativeValues s t) (op : Crypto.HMACSHA256.RISCV64.Op) :
    SameNativeValues (op.step s) (op.step t) := by
  cases op
  case scalar i => exact scalar_steps same i
  all_goals rw [same.overlay] <;> exact ⟨rfl, rfl, same.bytes⟩

private theorem chacha_steps {s t : CPU} (same : SameNativeValues s t) (op : Crypto.ChaCha20.RISCV64.Op) :
    SameNativeValues (op.step s) (op.step t) := by
  cases op
  case core inner => exact hmac_steps same inner
  all_goals rw [same.overlay] <;> exact ⟨rfl, rfl, same.bytes⟩

private theorem poly_steps {s t : CPU} (same : SameNativeValues s t) (op : Crypto.Poly1305.RISCV64.Op) :
    SameNativeValues (op.step s) (op.step t) := by
  cases op
  case core inner => exact chacha_steps same inner
  all_goals rw [same.overlay] <;> exact ⟨rfl, rfl, same.bytes⟩

private theorem aes_steps {s t : CPU} (same : SameNativeValues s t) (op : Crypto.AES128CTR.RISCV64.Op) :
    SameNativeValues (op.step s) (op.step t) := by
  cases op
  case core inner => exact poly_steps same inner
  case loadUnsignedWord d b off =>
    rw [same.overlay]
    have bytes := read32_agrees same.bytes (s.reg b + off)
    change SameNativeValues ((s.advance 4).put d ((s.mem.read32 (s.reg b + off)).zeroExtend 64))
      (((s.write t.mem).advance 4).put d ((t.mem.read32 (s.reg b + off)).zeroExtend 64))
    rw [bytes]
    exact ⟨rfl, rfl, same.bytes⟩
  case branchNonnegative r off =>
    rw [same.overlay]
    simp only [Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.reg_write]
    split <;> exact ⟨rfl, rfl, same.bytes⟩
  all_goals rw [same.overlay] <;> exact ⟨rfl, rfl, same.bytes⟩

private theorem inversion_steps {s t : CPU} (same : SameNativeValues s t) (op : Crypto.X25519.Invert.RISCV64.Op) :
    SameNativeValues (op.step s) (op.step t) := by
  cases op
  case core inner => exact aes_steps same inner
  all_goals rw [same.overlay] <;> exact ⟨rfl, rfl, same.bytes⟩

theorem NativeOp.step_values {s t : CPU} (same : SameNativeValues s t) (op : NativeOp) :
    SameNativeValues (op.step s) (op.step t) := by
  cases op
  case core inner => exact inversion_steps same inner
  all_goals rw [same.overlay] <;> exact ⟨rfl, rfl, same.bytes⟩

end Crypto.Ed25519.PublicKey.RISCV64
