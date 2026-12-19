import Proofs.Secp256k1Verify.X86Schedules
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open X86 Crypto.X86_64
open Crypto.HMACSHA256.X86_64
open PointAdd.X86_64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
attribute [local irreducible] expected tested framed

def primePool (base : BitVec 64) := base + 6088#64

def stackFootprint (s : Cpu) (p : BitVec 64) :=
  (frame s).Contains p ∨ (work (localSP s) 920).Contains p

def linkedText (base : BitVec 64) (p : BitVec 64) : Prop :=
    (∃ j, (⟨(LiftX.X86_64.family (liftBase base)).address j,byteLength ((LiftX.X86_64.family (liftBase base)).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨(family base).address j,byteLength ((family base).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨(PointMul.X86_64.family (base + destination .multiply)).address j,byteLength ((PointMul.X86_64.family (base + destination .multiply)).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨(PointAffine.X86_64.family (base + destination .affine)).address j,byteLength ((PointAffine.X86_64.family (base + destination .affine)).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨base + destination (operation (scalarSite j)),
      byteLength (fieldImage (fieldKind j))⟩ : Region).Contains p)

def stackBytes : Nat := 1816

def privateStack (s : Cpu) := stackRegion (s.regs.get .rsp) 1808

def borrowScope (base : BitVec 64) (s : Cpu) : BorrowScope where
  shared p := linkedText base p ∨ (⟨primePool base,464⟩ : Region).Contains p ∨
    (returnSlot s).Contains p ∨ (keyBuffer s).Contains p ∨ (messageBuffer s).Contains p ∨ (signatureBuffer s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (resultBuffer s).Contains p

variable {base a } {s t : Cpu}

theorem Invocation.stack_bound (c : Invocation base a s) :
    1808 ≤ (s.regs.get .rsp).toNat ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64 ∧
    ∀ p, stackFootprint s p ↔ (privateStack s).Contains p := by
  have fits := c.room
  refine ⟨fits.1,fits.2,?_⟩
  intro p
  simp only [stackFootprint,privateStack,localSP,frame,Crypto.HMACSHA256.stackRegion,work,Region.Contains]
  bv_omega

theorem Invocation.stack_extent (c : Invocation base a s) :
    (privateStack s).Valid ∧ (privateStack s).bytes + (returnSlot s).bytes = stackBytes := by
  have bottom := c.stack_bound.1
  refine ⟨?_,rfl⟩
  simp only [privateStack,Crypto.HMACSHA256.stackRegion,Region.Valid]
  bv_omega

/-- The exponent follows the first 400 bytes of field, order and generator data.
    The final 32 bytes hold the half-order used by the scalar comparison. -/
theorem literal_access (fits : (⟨primePool base,464⟩ : Region).Valid) (j : Fin 32) :
    (borrowScope base s).shared (base + 6488#64 + BitVec.ofNat 64 j.val) ∧
    (borrowScope base s).shared (primePool base + 432#64 + BitVec.ofNat 64 j.val) := by
  have hi := j.isLt
  constructor <;> right <;> left <;>
    simp only [Region.Valid,Region.Contains,primePool] at fits ⊢ <;> bv_omega

structure Call (base : BitVec 64) where
  cpu : Cpu
  authority : Authority
  invocation : Invocation base authority cpu
  grants : ScopedAuthority (borrowScope base cpu) authority
  text : ProtectedCode base (borrowScope base cpu)

end Crypto.Secp256k1.Verify.X86_64
