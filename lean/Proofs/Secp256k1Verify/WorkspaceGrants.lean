import Proofs.Secp256k1Verify.WorkSpace
import Proofs.Secp256k1Sign.MacRight
import Proofs.P256PointLoad.ARMResources
import Proofs.P256PointLoad.X86Invocation

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)
open Crypto.Baseline (Region Authority)
open Arm64 (Memory)

set_option maxHeartbeats 2200000

structure AccessWindow (read write : BitVec 64 → Prop) (sp : BitVec 64) (depth : Nat) : Prop
    extends Space sp depth where
  input : ∀ p, (work sp depth).Contains p → read p
  output : ∀ p, (work sp depth).Contains p → write p

def NativeWindow (m : Memory) :=
  AccessWindow (fun p => m.canRead p 1 = true) (fun p => m.canWrite p 1 = true)

def AuthorityWindow (a : Authority) :=
  AccessWindow (fun p => X86.canonical p = true ∧ a.readable p)
    (fun p => X86.canonical p = true ∧ a.writable p)

variable {m n : Memory} {auth : Authority} {sp : BitVec 64} {depth : Nat} {r : Region}

theorem NativeWindow.keep (h : NativeWindow m sp depth)
    (rights : Crypto.HMACSHA256.ARM64.GrantsPreserved m n) : NativeWindow n sp depth := by
  refine ⟨h.toSpace,fun p hp => rights.read p 1 (h.input _ hp),?_⟩
  intro p hp
  rw [rights.write]
  exact h.output p hp

theorem NativeWindow.permit (h : NativeWindow m sp depth)
    (fit : r.Valid ∧ Within r (work sp depth)) :
    Crypto.P256.PointLoad.ARM64.Readable m r ∧ Crypto.P256.PointLoad.ARM64.Writable m r :=
  ⟨⟨fit.1,fun p hp => h.input p (fit.2 _ hp)⟩,
   ⟨fit.1,fun p hp => h.output p (fit.2 _ hp)⟩⟩

theorem AuthorityWindow.permit (h : AuthorityWindow auth sp depth)
    (fit : r.Valid ∧ Within r (work sp depth)) :
    Crypto.P256.PointLoad.X86_64.Readable auth r ∧ Crypto.P256.PointLoad.X86_64.Writable auth r :=
  ⟨⟨fit.1,fun p hp => h.input p (fit.2 _ hp)⟩,
   ⟨fit.1,fun p hp => h.output p (fit.2 _ hp)⟩⟩

theorem Space.aligned_stack (h : Space sp depth) (link bytes : Nat)
    (l : link % 8 = 0) (b : bytes % 8 = 0) :
    (substack sp link bytes).base.toNat % 8 = 0 := by
  simp only [substack,Crypto.HMACSHA256.stackRegion]
  have := h.aligned
  bv_omega

theorem Space.child_stack (h : Space sp depth) (size : Nat) (fits : 8 + size ≤ depth) :
    size ≤ (sp - 8#64).toNat ∧ (sp - 8#64).toNat % 16 = 8 := by
  have lo := h.lower
  have al := h.aligned
  bv_omega

theorem Space.link_slot (sp : BitVec 64) : substack sp 0 8 = ⟨sp - 8#64,8⟩ := by
  simp [substack,Crypto.HMACSHA256.stackRegion]

theorem Space.stack_zero (sp : BitVec 64) (n : Nat) :
    substack sp 0 n = Crypto.HMACSHA256.stackRegion sp n := by
  simp [substack]

end Crypto.Secp256k1.Verify
