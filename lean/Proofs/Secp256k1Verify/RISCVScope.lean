import Proofs.Secp256k1Verify.RISCVSchedules
import Proofs.Secp256k1Verify.RISCVSystem
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64
open PointAdd.RISCV64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
attribute [local irreducible] expected tested framed

def padded {I : Type} (images : Crypto.RISCV64.Linked.Images I) (p : BitVec 64) : Prop :=
  ∃ j, ∃ k < byteLength (images.bytes j) + 2, p = images.address j + BitVec.ofNat 64 k

def primePool (base : BitVec 64) := base + 6072#64

def stackFootprint (s : CPU) (p : BitVec 64) :=
  (frame s).Contains p ∨ (work (localSP s) 992).Contains p

def linkedText (base : BitVec 64) (p : BitVec 64) : Prop :=
    padded (LiftX.RISCV64.imagesAt (liftBase base)) p ∨
    padded (program base) p ∨
    padded (PointMul.RISCV64.imagesAt (base + destination .multiply)) p ∨
    padded (PointAffine.RISCV64.imagesAt (base + destination .affine)) p ∨
    (∃ j, (∃ b, (scalarAt j).right = some b) ∧ ∃ k < byteLength (fieldImage (fieldKind j)) + 2,
      p = base + destination (operation (scalarSite j)) + BitVec.ofNat 64 k)

def stackBytes : Nat := 1936

def privateStack (s : CPU) := stackRegion (s.reg 2) 1936

def borrowScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := linkedText base p ∨ (⟨primePool base,464⟩ : Region).Contains p ∨
    (keyBuffer s).Contains p ∨ (messageBuffer s).Contains p ∨ (signatureBuffer s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (resultBuffer s).Contains p

variable {base } {s t : CPU}

theorem Invocation.stack_bound (c : Invocation base s) :
    1936 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat + 0 ≤ 2^64 ∧
    ∀ p, stackFootprint s p ↔ (privateStack s).Contains p := by
  have fits := c.room
  refine ⟨fits.1,fits.2,?_⟩
  intro p
  simp only [stackFootprint,privateStack,localSP,frame,stackRegion,work,Region.Contains]
  bv_omega

theorem Invocation.stack_extent (c : Invocation base s) :
    (privateStack s).Valid ∧ (privateStack s).bytes = stackBytes := by
  have bottom := c.stack_bound.1
  refine ⟨?_,rfl⟩
  simp only [privateStack,stackRegion,Region.Valid]
  bv_omega

/-- The exponent follows the first 400 bytes of field, order and generator data.
    The final 32 bytes hold the half-order used by the scalar comparison. -/
theorem literal_access (fits : (⟨primePool base,464⟩ : Region).Valid) (j : Fin 32) :
    (borrowScope base s).shared (base + 6472#64 + BitVec.ofNat 64 j.val) ∧
    (borrowScope base s).shared (primePool base + 432#64 + BitVec.ofNat 64 j.val) := by
  have hi := j.isLt
  constructor <;> right <;> left <;>
    simp only [Region.Valid,Region.Contains,primePool] at fits ⊢ <;> bv_omega

structure Call (base : BitVec 64) where
  cpu : CPU
  invocation : Invocation base cpu
  grants : ScopedPermissions (borrowScope base cpu) cpu.mem
  loaded : ImagesLoaded base cpu

theorem Call.text (c : Call base) : ProtectedCode base (borrowScope base c.cpu) := by
  have held (p) (hp : linkedText base p) : (borrowScope base c.cpu).protected p := .inl (.inl hp)
  constructor
  · intro f k h
    exact held _ (.inr (.inl ⟨f,k,by omega,rfl⟩))
  · intro f k h
    exact held _ (.inr (.inr (.inl ⟨f,k,by omega,rfl⟩)))
  · intro f k h
    exact held _ (.inl ⟨f,k,by omega,rfl⟩)
  · intro f k h
    exact held _ (.inr (.inr (.inr (.inl ⟨f,k,by omega,rfl⟩))))
  · intro j active k h
    exact held _ (.inr (.inr (.inr (.inr ⟨j,active,k,by omega,rfl⟩))))

end Crypto.Secp256k1.Verify.RISCV64
