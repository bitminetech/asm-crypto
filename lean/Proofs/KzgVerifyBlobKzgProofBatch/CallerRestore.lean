import Proofs.KzgVerifyBlobKzgProofBatch.CallerUnpublished

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.BlsMillerLoop (Stack Unchanged Within)

variable {l : Layout} {v : Input} {k : Stack} {size : Nat} {m n : Arm64.Memory}

theorem savedWord {base : Address}
    (same : Unchanged m n (stackRegion base size)) (valid : (stackRegion base size).Valid)
    (off : Nat) (fits : off + 8 ≤ size) :
    n.read64 (base - BitVec.ofNat 64 size + BitVec.ofNat 64 off) =
      m.read64 (base - BitVec.ofNat 64 size + BitVec.ofNat 64 off) :=
  BlsPairingCheck.keep_word (same.sub (regionSlice_inside _ off 8 valid fits))
    (regionSlice_valid _ off 8 valid fits)

/-- The x86 return address lies immediately above the stack available to the body. -/
structure ReturnSlot (l : Layout) (v : Input) (k : Stack) : Prop where
  valid : (⟨k.sp,8⟩ : Region).Valid
  scratch : (l.scratch v).Disjoint ⟨k.sp,8⟩
  output : l.out.Disjoint ⟨k.sp,8⟩

theorem above (fit : k.fits) : k.full.Disjoint ⟨k.sp,8⟩ := by
  intro q hits
  have endAt := frame_base_end k.sp k.size fit
  obtain ⟨⟨_,hi⟩,lo,_⟩ := hits
  change q.toNat < (k.sp - BitVec.ofNat 64 k.size).toNat + k.size at hi
  change k.sp.toNat ≤ q.toNat at lo
  omega

theorem Unpublished.returnWord (h : Unpublished l v k size m n)
    (fit : k.fits) (slot : ReturnSlot l v k) : n.read64 k.sp = m.read64 k.sp :=
  BlsPairingCheck.keep_word (fun q hit =>
    h.frame q (fun bad => slot.scratch q ⟨bad,hit⟩) (fun bad => above fit q ⟨bad,hit⟩)) slot.valid

#print axioms savedWord
#print axioms above
#print axioms Unpublished.returnWord
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
