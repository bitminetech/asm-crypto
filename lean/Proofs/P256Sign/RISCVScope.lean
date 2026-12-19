import Proofs.P256Sign.RISCVBudget
import Proofs.HMACSHA256.RISCV64EntryConcurrency
import Proofs.P256Sign.RISCVSystem
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.Sign.RISCV64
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

def linkedText (base : BitVec 64) (p : BitVec 64) : Prop :=
  linkedCode (base + destination .mac) p ∨ hmacSailPaddedText (base + destination .mac) p ∨
    padded (program base) p ∨
    padded (PointMul.RISCV64.imagesAt (base + destination .multiply)) p ∨
    padded (PointAffine.RISCV64.imagesAt (base + destination .affine)) p ∨
    (∃ j, (∃ b, (scalarAt j).right = some b) ∧ ∃ k < byteLength (fieldImage (fieldKind j)) + 2,
      p = base + destination (operation (scalarSite j)) + BitVec.ofNat 64 k)

def stackBytes : Nat := 2112

def privateStack (s : CPU) := stackRegion (s.reg 2) 2112

def borrowScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := linkedText base p ∨ (⟨primePool base,368⟩ : Region).Contains p ∨
    (input s).Contains p ∨ (messageBuffer s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (resultBuffer s).Contains p

variable {base } {s t : CPU}

theorem Invocation.stack_bound (c : Invocation base s) :
    2112 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat + 0 ≤ 2^64 ∧
    ∀ p, stackFootprint s p ↔ (privateStack s).Contains p := by
  have fits := c.front.layout.stack
  have low := c.area.space.lower
  unfold localBase at low
  refine ⟨by bv_omega,by bv_omega,?_⟩
  intro p
  rw [stackFootprint,(decision c.front.entry).stack]
  simp only [privateStack,frame,stackRegion,work,Region.Contains]
  bv_omega

theorem Invocation.stack_extent (c : Invocation base s) :
    (privateStack s).Valid ∧ (privateStack s).bytes = stackBytes := by
  have bottom := c.stack_bound.1
  refine ⟨?_,rfl⟩
  simp only [privateStack,stackRegion,Region.Valid]
  bv_omega

/-- The last 32 bytes of the constant table hold the scalar exponent. -/
theorem literal_access (fits : (⟨primePool base,368⟩ : Region).Valid) (j : Fin 32) :
    (borrowScope base s).shared (base + 0x2768#64 + BitVec.ofNat 64 j.val) ∧
    (borrowScope base s).shared (primePool base + 336#64 + BitVec.ofNat 64 j.val) := by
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
    exact held _ (.inr (.inr (.inl ⟨f,k,by omega,rfl⟩)))
  · intro f k h
    exact held _ (.inr (.inr (.inr (.inl ⟨f,k,by omega,rfl⟩))))
  · intro f k h
    exact held _ (.inr (.inr (.inr (.inr (.inl ⟨f,k,by omega,rfl⟩)))))
  · intro j active k h
    exact held _ (.inr (.inr (.inr (.inr (.inr ⟨j,active,k,by omega,rfl⟩)))))

end Crypto.P256.Sign.RISCV64
