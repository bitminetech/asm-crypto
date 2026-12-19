import Proofs.Secp256k1Sign.X86Budget
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.Sign.X86_64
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

def linkedText (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (p : BitVec 64) : Prop :=
  ProfileEntryImages fast (macSystem os) (base + destination os .mac) p ∨
    (∃ j, (⟨(family os base).address j,byteLength ((family os base).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨(PointMul.X86_64.family (base + destination os .multiply)).address j,byteLength ((PointMul.X86_64.family (base + destination os .multiply)).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨(PointAffine.X86_64.family (base + destination os .affine)).address j,byteLength ((PointAffine.X86_64.family (base + destination os .affine)).bytes j)⟩ : Region).Contains p) ∨
    (∃ j, (⟨base + destination os (operation (scalarSite j)),
      byteLength (fieldImage (fieldKind j))⟩ : Region).Contains p)

def stackBytes : Nat := 1992

def privateStack (s : Cpu) := stackRegion (s.regs.get .rsp) 1984

def borrowScope (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (s : Cpu) : BorrowScope where
  shared p := linkedText fast os base p ∨ (⟨primePool base,464⟩ : Region).Contains p ∨
    (returnSlot s).Contains p ∨ (input s).Contains p ∨ (messageBuffer s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (resultBuffer s).Contains p

variable {fast os base a } {s t : Cpu}

theorem Invocation.stack_bound (c : Invocation fast os base a s) :
    1984 ≤ (s.regs.get .rsp).toNat ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64 ∧
    ∀ p, stackFootprint s p ↔ (privateStack s).Contains p := by
  have fits := c.front.layout.stack
  have low := c.area.space.lower
  unfold localBase at low
  refine ⟨by bv_omega,c.front.layout.top,?_⟩
  intro p
  rw [stackFootprint,(decision c.front.entry).stack]
  simp only [privateStack,frame,Crypto.HMACSHA256.stackRegion,work,Region.Contains]
  bv_omega

theorem Invocation.stack_extent (c : Invocation fast os base a s) :
    (privateStack s).Valid ∧ (privateStack s).bytes + (returnSlot s).bytes = stackBytes := by
  have bottom := c.stack_bound.1
  refine ⟨?_,rfl⟩
  simp only [privateStack,Crypto.HMACSHA256.stackRegion,Region.Valid]
  bv_omega

/-- The exponent follows the first 400 bytes of field, order and generator data.
    The final 32 bytes hold the half-order used by the RV64 comparison. -/
theorem literal_access (fits : (⟨primePool base,464⟩ : Region).Valid) (j : Fin 32) :
    (borrowScope fast os base s).shared (base + 0x2268#64 + BitVec.ofNat 64 j.val) ∧
    (borrowScope fast os base s).shared (primePool base + 432#64 + BitVec.ofNat 64 j.val) := by
  have hi := j.isLt
  constructor <;> right <;> left <;>
    simp only [Region.Valid,Region.Contains,primePool] at fits ⊢ <;> bv_omega

structure Call (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) where
  cpu : Cpu
  authority : Authority
  invocation : Invocation fast os base authority cpu
  grants : ScopedAuthority (borrowScope fast os base cpu) authority
  text : ProtectedCode os base (borrowScope fast os base cpu)

end Crypto.Secp256k1.Sign.X86_64
