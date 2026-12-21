import Proofs.KzgVerifyCellKzgProofBatch.LinearHeader

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged Within)
open BatchImages.Workspace (slot cellData cellMsm Usable)

def pool (l : Layout) (v : Input) :=
  slot (l.scratch v) (cellMsm v.commitments.size) (39208 + 32*v.commitments.size)

variable {l : Layout} {v : Input} {k : Linear} {ptr : Address} {kept : Nat}

theorem pool_eq (l : Layout) (v : Input) (ptr : Address) (k : Linear) (kept : Nat) :
    ((separate l v ptr).request k l v kept).scratch = pool l v := by
  simp only [separate,Header.request,G1Lincomb.Request.scratch,Columns.area,Columns.scratch]
  rfl

theorem pool_info (valid : l.Valid v) (ok : Ready v) :
    Usable (l.scratch v) (cellMsm v.commitments.size) (39208 + 32*v.commitments.size) := by
  have h := valid.workspace ok.space
  have room := h.space
  apply h.usable <;> unfold cellMsm cellData <;> omega

theorem sufficient (k : Linear) (bound : kept ≤ v.commitments.size) (l : Layout) (ptr : Address) :
    37160 + 32*count v.commitments.size kept k ≤ (separate l v ptr).size := by
  cases k <;> simp only [count,separate] <;> omega

theorem pool_data (k : Linear) (valid : l.Valid v) (ok : Ready v)
    (bound : kept ≤ v.commitments.size) : (k.request l v kept).data.Disjoint (pool l v) := by
  have h := valid.workspace ok.space
  have space := h.space
  have fit : 8 + cellMsm v.commitments.size + (39208 + 32*v.commitments.size) ≤ (l.scratch v).bytes := by
    unfold cellMsm cellData
    omega
  cases k with
  | proofs | scaled =>
    exact h.separate (a := 278528 + 160*v.commitments.size) (al := 144*v.commitments.size)
      (by unfold cellMsm cellData; omega) fit
  | commitments =>
    exact h.separate (a := 278528 + 16*v.commitments.size) (al := 144*kept)
      (by unfold cellMsm cellData; omega) fit
  | interpolant =>
    have inside := Crypto.HMACSHA256.regionSlice_inside _ 589824 (144*64) valid.settings
      (by change _ ≤ 1198368; decide)
    exact fun q hit => (valid.stable .settings).1 q
      ⟨inside q hit.1,(pool_info valid ok).inside q hit.2⟩

theorem pool_table (k : Linear) (valid : l.Valid v) (ok : Ready v)
    (bound : kept ≤ v.commitments.size) : (k.request l v kept).table.Disjoint (pool l v) := by
  have h := valid.workspace ok.space
  have space := h.space
  exact h.separate (a := weights v.commitments.size k)
    (al := 32*count v.commitments.size kept k) (b := cellMsm v.commitments.size)
    (bl := 39208 + 32*v.commitments.size)
    (by cases k <;> simp only [weights,count,cellMsm,cellData] <;> omega)
    (by unfold cellMsm cellData; omega)

theorem pool_result (k : Linear) (valid : l.Valid v) (ok : Ready v) :
    (slot (l.scratch v) k.result 144).Disjoint (pool l v) := by
  have h := valid.workspace ok.space
  have space := h.space
  apply h.separate
  · cases k <;> simp only [result,cellMsm,cellData] <;> omega
  · unfold cellMsm cellData
    omega

theorem separate_ready (k : Linear) (valid : l.Valid v) (ok : Ready v)
    (bound : kept ≤ v.commitments.size)
    (length : (Region.mk ptr 8).Valid) (aligned : ptr.toNat % 8 = 0)
    (free : (Region.mk ptr 8).Disjoint (l.scratch v)) :
    let q := (separate l v ptr).request k l v kept
    q.Valid ∧ q.Aligned := by
  obtain ⟨prev,al⟩ := ready k valid ok.space bound
  have poolValid := pool_info valid ok
  have h := valid.workspace ok.space
  have room := h.space
  have size := h.valid
  unfold Region.Valid at size
  have out := h.usable k.result 144 (by cases k <;> decide) (by cases k <;> simp [result] <;> omega)
  have base : (separate l v ptr).work = (pool l v).base :=
    by simpa only [separate,Header.request,G1Lincomb.Request.scratch] using
      congrArg Region.base (pool_eq l v ptr k kept)
  refine ⟨⟨prev.fit,?_,?_,prev.data,prev.table,length,?_,prev.output,?_,?_⟩,
    al.1,al.2.1,aligned,?_,al.2.2.2.2⟩
  · change 8 ≤ 39208 + 32*v.commitments.size
    omega
  · change 39208 + 32*v.commitments.size < 2^64
    omega
  · rw [pool_eq]
    exact poolValid.valid
  · rw [pool_eq]
    exact fun q hit => pool_result k valid ok q ⟨hit.2,hit.1⟩
  · intro q shared write
    unfold G1Lincomb.Request.writable at write
    rw [pool_eq] at write
    rcases shared with pt | sc | ct <;> rcases write with work | res
    · exact pool_data k valid ok bound q ⟨pt,work⟩
    · exact prev.fixed q (.inl pt) (.inr res)
    · exact pool_table k valid ok bound q ⟨sc,work⟩
    · exact prev.fixed q (.inr (.inl sc)) (.inr res)
    · exact free q ⟨ct,poolValid.inside q work⟩
    · exact free q ⟨ct,out.inside q res⟩
  · change (separate l v ptr).work.toNat % 8 = 0
    rw [base]
    exact poolValid.aligned

#print axioms pool_eq
#print axioms pool_info
#print axioms sufficient
#print axioms pool_data
#print axioms pool_table
#print axioms pool_result
#print axioms separate_ready
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
