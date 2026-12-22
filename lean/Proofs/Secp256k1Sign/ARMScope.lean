import Proofs.Secp256k1Sign.ARMBudget
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.HMACSHA256.ARM64
open PointAdd.ARM64 (fieldCode)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
attribute [local irreducible] expected tested framed

def linkedText (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (p : BitVec 64) : Prop :=
  profileEntryLinked fast (macSystem os) (base + destination os .mac) p ∨
    (∃ j, (⟨((program os base) j).base,((program os base) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨((PointMul.ARM64.imageAt (base + destination os .multiply)) j).base,((PointMul.ARM64.imageAt (base + destination os .multiply)) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨((PointAffine.ARM64.imageAt (base + destination os .affine)) j).base,((PointAffine.ARM64.imageAt (base + destination os .affine)) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨(leafImage os base j).base,(leafImage os base j).code.length⟩ : Region).Contains p)

def stackBytes : Nat := 2032

def privateStack (s : State) := stackRegion (s.sp) 2032

def borrowScope (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) : BorrowScope where
  shared p := linkedText fast os base p ∨ (⟨primePool base,464⟩ : Region).Contains p ∨
    (input s).Contains p ∨ (messageBuffer s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (resultBuffer s).Contains p

variable {fast os base a } {s t : State}

theorem Invocation.stack_bound (c : Invocation fast os base a s) :
    2032 ≤ (s.sp).toNat ∧ (s.sp).toNat + 0 ≤ 2^64 ∧
    ∀ p, stackFootprint s p ↔ (privateStack s).Contains p := by
  have fits := c.front.layout.stack
  have low := c.area.space.lower
  unfold localBase at low
  refine ⟨by bv_omega,by bv_omega,?_⟩
  intro p
  rw [stackFootprint,(decision c.front.entry).stack]
  simp only [privateStack,frame,stackRegion,work,Region.Contains]
  bv_omega

theorem Invocation.stack_extent (c : Invocation fast os base a s) :
    (privateStack s).Valid ∧ (privateStack s).bytes = stackBytes := by
  have bottom := c.stack_bound.1
  refine ⟨?_,rfl⟩
  simp only [privateStack,stackRegion,Region.Valid]
  bv_omega

/-- The exponent follows the first 400 bytes of field, order and generator data.
    The final 32 bytes hold the half-order used by the RV64 comparison. -/
theorem literal_access (fits : (⟨primePool base,464⟩ : Region).Valid) (j : Fin 32) :
    (borrowScope fast os base s).shared (base + 0x19c0#64 + BitVec.ofNat 64 j.val) ∧
    (borrowScope fast os base s).shared (primePool base + 432#64 + BitVec.ofNat 64 j.val) := by
  have hi := j.isLt
  constructor <;> right <;> left <;>
    simp only [Region.Valid,Region.Contains,primePool] at fits ⊢ <;> bv_omega

structure Call (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) where
  cpu : State
  authority : Authority
  fpcr : BitVec 32
  invocation : Invocation fast os base authority cpu
  grants : ScopedPermissions (borrowScope fast os base cpu) cpu.mem

theorem Call.text (c : Call fast os base) : ProtectedCode fast os base (borrowScope fast os base c.cpu) :=
  ⟨fun _ h => .inl (.inl (.inl h))⟩

end Crypto.Secp256k1.Sign.ARM64
