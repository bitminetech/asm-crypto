import Proofs.KzgVerifyBlobKzgProofBatch.StackSlots

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice
  regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)

def locals (k : Stack) (n : Nat) : Region := ⟨k.body,n⟩

structure Split (k : Stack) (n saved : Nat) : Prop where
  localValid : (locals k n).Valid
  savedValid : (stackRegion k.sp saved).Valid
  localIn : Within (locals k n) k.full
  savedLocal : Within (stackRegion k.sp saved) k.localFrame
  savedIn : Within (stackRegion k.sp saved) k.full
  disjoint : (locals k n).Disjoint (stackRegion k.sp saved)

variable {k : Stack} {n saved : Nat} {l : Layout} {v : Input}

theorem splitFrame (fit : k.fits) (eq : k.own = n + saved) : Split k n saved := by
  have own : k.own ≤ k.sp.toNat := Nat.le_trans (by unfold Stack.size; omega) fit
  have valid : k.localFrame.Valid := stackRegion_valid _ _ own
  have head : regionSlice k.localFrame 0 n = locals k n := by
    simp [locals,Stack.body,Stack.localFrame,stackRegion,regionSlice]
  have tail : regionSlice k.localFrame n saved = stackRegion k.sp saved := by
    rw [Stack.localFrame,stackRegion_slice _ _ _ _ (by omega),eq,Nat.add_sub_cancel_left]
    rfl
  have h : 0 + n ≤ k.localFrame.bytes := by change 0 + n ≤ k.own; omega
  have t : n + saved ≤ k.localFrame.bytes := eq.ge
  constructor
  · rw [← head]
    exact regionSlice_valid _ _ _ valid h
  · rw [← tail]
    exact regionSlice_valid _ _ _ valid t
  · rw [← head]
    exact Within.trans (regionSlice_inside _ _ _ valid h) (Stack.local_in fit)
  · rw [← tail]
    exact regionSlice_inside _ _ _ valid t
  · rw [← tail]
    exact Within.trans (regionSlice_inside _ _ _ valid t) (Stack.local_in fit)
  · rw [← head,← tail]
    exact regionSlices_disjoint _ _ _ _ _ valid (by omega) t

theorem Space.transport (h : Space l v k) {m t : Arm64.Memory} {r : Region}
    (data : Contents l v m) (inside : Within r k.full)
    (kept : ∀ q, ¬r.Contains q → t.cells q = m.cells q) : Contents l v t := by
  refine data.keep h.valid ?_ ?_
  · intro i q hit
    exact kept q (fun loc => h.inputs i q ⟨inside q loc,hit⟩)
  · intro q hit
    exact kept q (fun loc => h.scratch q ⟨inside q loc,h.valid.header_in q hit⟩)

#print axioms splitFrame
#print axioms Space.transport
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
