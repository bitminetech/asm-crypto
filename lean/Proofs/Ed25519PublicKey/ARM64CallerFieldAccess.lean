import Proofs.Ed25519PublicKey.ARM64PointResources

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)
open Crypto.Reference.SHA512Block (Word)

def pointStackAddress (root : Word) (off : Nat) : Word :=
  root - 1504#64 + BitVec.ofNat 64 off

private theorem pointStackAddress_add (root : Word) (off i : Nat) :
    pointStackAddress root off + BitVec.ofNat 64 (i * 8) =
      pointStackAddress root (off + i * 8) := by
  unfold pointStackAddress
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem pointField_readFromStack {root : Word} {s : Arm64.State} (rights : PointStackGrants root s)
    (off : Nat) (extent : off + 32 ≤ 1504) :
    ∀ i : Fin 4, s.mem.canRead (pointStackAddress root off + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
  intro i
  rw [pointStackAddress_add]
  exact (rights (off + i.val * 8) (by have := i.isLt; omega)).1

theorem pointField_writeFromStack {root : Word} {s : Arm64.State} (rights : PointStackGrants root s)
    (off : Nat) (extent : off + 32 ≤ 1504) :
    ∀ i : Fin 4, s.mem.canWrite (pointStackAddress root off + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
  intro i
  rw [pointStackAddress_add]
  exact (rights (off + i.val * 8) (by have := i.isLt; omega)).2

private theorem pointField_scratchAccess {root : Word} {s : Arm64.State} (rights : PointStackGrants root s)
    (off : Nat) (extent : off + 64 ≤ 1504) (sp : s.sp = pointStackAddress root (off + 64))
    (aligned : s.spAligned = true) :
    s.spAligned = true ∧ Crypto.X25519.Mul.ARM64.StackRead s.mem (Crypto.X25519.Mul.ARM64.scratch s) ∧
      Crypto.X25519.Mul.ARM64.StackWrite s.mem (Crypto.X25519.Mul.ARM64.scratch s) := by
  have scratch : Crypto.X25519.Mul.ARM64.scratch s = pointStackAddress root off := by
    unfold Crypto.X25519.Mul.ARM64.scratch pointStackAddress at *
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
    change (root - 1504#64 + BitVec.ofNat 64 off) + 64#64 - 64#64 = _
    exact BitVec.add_sub_cancel _ _
  refine ⟨aligned, ?_, ?_⟩
  · intro i
    rw [scratch, pointStackAddress_add]
    exact (rights (off + i.val * 8) (by have := i.isLt; omega)).1
  · intro i
    rw [scratch, pointStackAddress_add]
    exact (rights (off + i.val * 8) (by have := i.isLt; omega)).2

theorem pointFieldAccess_fromStack {op : FieldOperation} {root : Word} {s : Arm64.State}
    (rights : PointStackGrants root s)
    (dst src : Nat) (dstFits : dst + 32 ≤ 1504) (srcFits : src + 32 ≤ 1504)
    (dstAt : s.readReg64 .x0 = pointStackAddress root dst) (srcAt : s.readReg64 .x1 = pointStackAddress root src)
    (right : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true)
    (scratch : op = .mul → ∃ off : Nat, off + 64 ≤ 1504 ∧ s.sp = pointStackAddress root (off + 64) ∧ s.spAligned = true) :
    FieldAccess op s := by
  constructor
  · exact ⟨srcAt.symm ▸ pointField_readFromStack rights src srcFits, right,
      dstAt.symm ▸ pointField_writeFromStack rights dst dstFits⟩
  · intro mul
    obtain ⟨off, fits, sp, aligned⟩ := scratch mul
    exact pointField_scratchAccess rights off fits sp aligned

end Crypto.Ed25519.PublicKey.ARM64
