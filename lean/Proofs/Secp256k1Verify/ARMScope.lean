import Proofs.Secp256k1Verify.ARMSchedules
import Proofs.Secp256k1Verify.ARMSystem
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.Verify.ARM64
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

def primePool (base : BitVec 64) := base + 4688#64

def stackFootprint (s : State) (p : BitVec 64) :=
  (frame s).Contains p ∨ (work (localSP s) 928).Contains p

def linkedText (base : BitVec 64) (p : BitVec 64) : Prop :=
    (∃ j, (⟨((LiftX.ARM64.imageAt (liftBase base)) j).base,((LiftX.ARM64.imageAt (liftBase base)) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨((program base) j).base,((program base) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨((PointMul.ARM64.imageAt (base + destination .multiply)) j).base,((PointMul.ARM64.imageAt (base + destination .multiply)) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨((PointAffine.ARM64.imageAt (base + destination .affine)) j).base,((PointAffine.ARM64.imageAt (base + destination .affine)) j).code.length⟩ : Region).Contains p) ∨
    (∃ j, (⟨(leafImage base j).base,(leafImage base j).code.length⟩ : Region).Contains p)

def stackBytes : Nat := 1856

def privateStack (s : State) := stackRegion (s.sp) 1856

def borrowScope (base : BitVec 64) (s : State) : BorrowScope where
  shared p := linkedText base p ∨ (⟨primePool base,464⟩ : Region).Contains p ∨
    (keyBuffer s).Contains p ∨ (messageBuffer s).Contains p ∨ (signatureBuffer s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (resultBuffer s).Contains p

variable {base} {s t : State}

theorem Invocation.stack_bound (c : Invocation base s) :
    1856 ≤ (s.sp).toNat ∧ (s.sp).toNat + 0 ≤ 2^64 ∧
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
    (borrowScope base s).shared (base + 5088#64 + BitVec.ofNat 64 j.val) ∧
    (borrowScope base s).shared (primePool base + 432#64 + BitVec.ofNat 64 j.val) := by
  have hi := j.isLt
  constructor <;> right <;> left <;>
    simp only [Region.Valid,Region.Contains,primePool] at fits ⊢ <;> bv_omega

structure Call (base : BitVec 64) where
  cpu : State
  fpcr : BitVec 32
  invocation : Invocation base cpu
  grants : ScopedPermissions (borrowScope base cpu) cpu.mem

end Crypto.Secp256k1.Verify.ARM64
