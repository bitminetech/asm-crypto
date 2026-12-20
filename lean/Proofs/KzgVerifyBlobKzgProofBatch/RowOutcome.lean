import Proofs.KzgVerifyBlobKzgProofBatch.RowStep

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open EthLib.Cryptography.Kzg (Blob Bytes48 validateKzgG1Point)

def branch (k : Check) (code : Address) : Option Check := if code = 0 then none else some k

inductive Checked (r : BlobRow) (b : Blob) (c p : Bytes48) (m : Memory) :
    Memory → Option Check → Prop where
  | commitment {t code} (value : PointResult c (Column.cg.cell r.scratch r.count r.index).base t code)
      (bad : code ≠ 0) : Checked r b c p m t (some .commitment)
  | parse {u t code} (first : PointResult c (Column.cg.cell r.scratch r.count r.index).base u 0)
      (parser : r.Parsed b t code) (bad : code ≠ 0) : Checked r b c p m t (some .parse)
  | proof {u t code} (data : ThroughEval r b c m u)
      (last : PointResult p (Column.pg.cell r.scratch r.count r.index).base t code)
      (frame : Limited r (Column.pg.cell r.scratch r.count r.index) u t) :
      Checked r b c p m t (branch .proof code)

variable {r : BlobRow} {m t u : Memory} {v : Input} {a d : Batch} {k : Option Check}
  {b : Blob} {c p : Bytes48} {i : Nat} {w : Region}

theorem Checked.outcome (h : Checked r b c p m t k) (valid : r.Valid) :
    (∃ err, k = some err ∧ Rejected b c p err) ∨
    (k = none ∧ ∃ x : Values, x.Correct b c p ∧ Stored r.scratch r.count r.index t x ∧
      Preserves r.scratch r.count r.index m t) := by
  cases h with
  | commitment value bad =>
    obtain ⟨_,fail,_⟩ := value.outcome.resolve_left (by rintro ⟨_,_,eq,_⟩;exact bad eq)
    exact .inl ⟨_,rfl,.commitment fail⟩
  | parse first parser bad =>
    obtain ⟨_,hc,_⟩ := first.outcome.resolve_right (by rintro ⟨_,_,eq⟩;cases eq)
    obtain ⟨_,fail⟩ := parser.result.resolve_left (fun ok => bad ok.1)
    exact .inl ⟨_,rfl,.parse hc fail⟩
  | proof data last frame =>
    rcases data.finish valid last frame with ⟨raw,fail⟩|⟨zero,ok⟩
    · exact .inl ⟨.proof,by rw [raw];rfl,fail⟩
    · exact .inr ⟨by rw [zero];rfl,ok⟩

theorem Prefix.unique (h : Prefix v i a) (g : Prefix v i d) : a = d :=
  Except.ok.inj (h.done.symm.trans g.done)

structure Current (v : Input) (r : BlobRow) (m : Memory) (a : Batch) : Prop where
  valid : r.Valid
  count : r.count = v.blobs.size
  size : r.capacity = v.capacity
  rows : Rows v r.scratch m r.index a

namespace Current

theorem lt (h : Current v r m a) : r.index < v.blobs.size := h.valid.range.trans_eq h.count

def checkedAt (h : Current v r m a) (t : Memory) (k : Option Check) :=
  Checked r (v.blobs[r.index]'h.lt)
    (v.commitments[r.index]'(h.lt.trans_eq h.rows.commitments.symm))
    (v.proofs[r.index]'(h.lt.trans_eq h.rows.proofs.symm)) m t k

theorem outcome (h : Current v r m a) (walk : h.checkedAt t k) :
    (∃ err, k = some err ∧ Failed v r.index a err ∧ reference v = (err.code,none)) ∨
    (k = none ∧ ∃ next, Rows v r.scratch t (r.index+1) next) := by
  rcases Checked.outcome walk h.valid with ⟨err,hk,bad⟩|⟨hk,x,correct,stored,same⟩
  · have f : Failed v r.index a err := ⟨h.rows.toPrefix,h.lt,bad⟩
    exact .inl ⟨err,hk,f,f.answer⟩
  · have ready := h.valid.ready
    rw [h.count,h.size] at ready
    rw [h.count] at stored same
    exact .inr ⟨hk,_,(h.rows.keep ready same).step h.lt correct stored⟩

theorem cannot_step {err} (f : Failed v i a err) (h : Prefix v (i+1) d) : False := by
  have bad := h.done
  rw [f.next f.lt,row] at bad
  rcases f with ⟨_,_,badRow⟩
  cases badRow with
  | commitment b => rw [bad_commitment b] at bad;cases bad
  | parse c b => rw [bad_blob c b] at bad;cases bad
  | proof c a z v b => rw [bad_proof c a z v b] at bad;cases bad

theorem synchronized {n : Memory} (h : Current v r m a) (g : Current v r n d)
    {other : Option Check} (left : h.checkedAt t k) (right : g.checkedAt u other) :
    k = other ∧ ((∃ err, k = some err ∧ reference v = (err.code,none)) ∨
      (k = none ∧ ∃ next, Rows v r.scratch t (r.index+1) next ∧ Rows v r.scratch u (r.index+1) next)) := by
  rcases h.outcome left with ⟨e,rfl,f₁,fail⟩ | ⟨rfl,x,l⟩ <;>
    rcases g.outcome right with ⟨f,rfl,f₂,bad⟩ | ⟨rfl,y,j⟩
  · have eq := (congrArg Prod.fst (fail.symm.trans bad) : e.code = f.code)
    have same : e = f := by cases e <;> cases f <;> simp [Check.code] at eq ⊢
    exact ⟨congrArg some same,.inl ⟨e,rfl,fail⟩⟩
  · exact False.elim (cannot_step f₁ j.toPrefix)
  · exact False.elim (cannot_step f₂ l.toPrefix)
  · have eq := l.toPrefix.unique j.toPrefix
    subst y
    exact ⟨rfl,.inr ⟨rfl,x,l,j⟩⟩

end Current
#print axioms Checked.outcome
#print axioms Prefix.unique
#print axioms Current.lt
#print axioms Current.outcome
#print axioms Current.cannot_step
#print axioms Current.synchronized
end Crypto.Kzg.VerifyBlobKzgProofBatch
