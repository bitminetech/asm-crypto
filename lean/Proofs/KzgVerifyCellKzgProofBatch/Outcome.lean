import Proofs.KzgVerifyCellKzgProofBatch.Validation
import Proofs.KzgVerifyBlobKzgProofBatch.Result

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals KzgError
  uncompressG1 cellToCosetEvals computePowers size_computePowers computeVerifyCellKzgProofBatchChallenge)
open EthLib.Cryptography.Bls (Fr G1 pairingCheck)
open Crypto.Reference.KzgCellIndices
open BatchImages.ArrayLengths (parsed_size)
open BatchImages.CellParsing
open VerifyBlobKzgProofBatch (Point combine combine_ok combine_call)
open BatchResult

def addRow (acc : Array Fr) (row : Fr × CosetEvals × Fr) :=
  interpolateStep acc row.1 row.2.1 row.2.2

private theorem rows (xs : List (Fr × CosetEvals × Fr)) (acc : Array Fr)
    (width : acc.size = 64) (valid : ∀ x ∈ xs, x.2.1.size = 64) :
    ∃ sum, xs.foldlM addRow acc = .ok sum ∧ sum.size = 64 := by
  induction xs generalizing acc with
  | nil => exact ⟨acc,rfl,width⟩
  | cons x xs ih =>
    obtain ⟨a,ok,len⟩ := interpolated x.2.1 x.1 (valid x List.mem_cons_self)
    obtain ⟨next,size⟩ := step acc a x.1 x.2.1 x.2.2 ok width len
    rw [List.foldlM_cons,addRow,next]
    exact ih _ size (fun y hy => valid y (List.mem_cons_of_mem _ hy))

variable {v : Input} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem Parsed.sum (h : Parsed v cs es ps) (shifts powers : Array Fr) :
    ∃ sum, (shifts.zip (es.zip powers)).foldlM addRow (Array.replicate 64 Fr.zero) = .ok sum ∧
      sum.size = 64 := by
  rw [← Array.foldlM_toList]
  apply rows _ _ (Array.size_replicate ..)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem
    (show x ∈ shifts.zip (es.zip powers) from Array.mem_def.mpr hx)
  have lt : i < es.size := by rw [Array.size_zip,Array.size_zip] at hi; omega
  simp only [Array.getElem_zip]
  obtain ⟨cell,_,ok⟩ := source h.cellsOK (Array.getElem_mem lt)
  exact cell_width cell _ ok

theorem Parsed.shifts (h : Parsed v cs es ps) :
    ∃ shifts, (v.indices.map indexValue).toArray.mapM shiftAt = .ok shifts := by
  apply complete
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (show i ∈ v.indices.map indexValue by simpa using hi)
  have valid := h.valid
  unfold check at valid
  split at valid
  · rename_i all
    exact shift_valid _ (of_decide_eq_true (List.all_eq_true.mp all b hb))
  contradiction

inductive Linear where
  | proofs | commitments | interpolant | scaled

structure Values where
  points : Array Point
  proofs : Array Point
  shifts : Array Fr
  sum : Array Fr
  powers : Array Fr
  totals : Array Fr

namespace Values
def scaled (a : Values) := Array.zipWith (fun p h => p * h ^ (Fr.ofNat 64)) a.powers a.shifts

def terms (v : Input) (a : Values) : Linear → Array Point × Array Fr
  | .proofs => (a.proofs,a.powers)
  | .commitments => (a.points,a.totals)
  | .interpolant => (v.setup.g1Monomial.toArray.extract 0 64,a.sum)
  | .scaled => (a.proofs,a.scaled)

def term (v : Input) (a : Values) (k : Linear) :=
  combine (a.terms v k).1 (a.terms v k).2

def right (v : Input) (a : Values) :=
  G1.add (G1.add (a.term v .commitments) (G1.neg (a.term v .interpolant))) (a.term v .scaled)

def verdict (v : Input) (a : Values) :=
  pairingCheck #[(a.term v .proofs,v.setup.g2Monomial[64]),(a.right v,G1.neg v.setup.g2Monomial[0])]

structure Valid (v : Input) (cs : Array KZGCommitment) (es : Array CosetEvals)
    (ps : Array KZGProof) (a : Values) : Prop extends Parsed v cs es ps where
  cg : (scan cs.toList).1.mapM (fun c => uncompressG1 c.bytes) = .ok a.points
  pg : ps.mapM (fun p => uncompressG1 p.bytes) = .ok a.proofs
  shiftsOK : (v.indices.map indexValue).toArray.mapM shiftAt = .ok a.shifts
  powersOK : a.powers = computePowers (computeVerifyCellKzgProofBatchChallenge
    (scan cs.toList).1 (scan cs.toList).2 (v.indices.map indexValue).toArray es ps)
      (v.indices.map indexValue).toArray.size
  totalsOK : a.totals = weights (scan cs.toList).1.size (scan cs.toList).2 a.powers
  sumOK : (a.shifts.zip (es.zip a.powers)).foldlM addRow (Array.replicate 64 Fr.zero) = .ok a.sum
  width : a.sum.size = 64

variable {a : Values}

theorem Valid.lengths (h : Valid v cs es ps a) (k : Linear) :
    (a.terms v k).1.size = (a.terms v k).2.size := by
  have p : a.proofs.size = v.indices.length := by
    rw [parsed_size _ _ h.pg]
    simpa [h.indices,h.proofs] using parsed_size _ _ h.proofsOK
  have n : a.powers.size = v.indices.length := by simp [h.powersOK,size_computePowers]
  cases k with
  | proofs => exact p.trans n.symm
  | commitments =>
    change a.points.size = a.totals.size
    rw [h.totalsOK,weights_size,parsed_size _ _ h.cg]
  | interpolant =>
    simp only [terms,h.width,Array.size_extract,Vector.size_toArray]
    rfl
  | scaled =>
    simp [terms,scaled,p,n,parsed_size _ _ h.shiftsOK]

theorem Valid.linear (h : Valid v cs es ps a) (k : Linear) :
    G1Lincomb.reference (37160 + 32 * (a.terms v k).1.size)
      (a.terms v k).1 (a.terms v k).2 = (0,some (a.term v k)) :=
  combine_call (h.lengths k)

theorem Valid.equation (h : Valid v cs es ps a) :
    VerifyCellKzgProofBatch.equation v.setup (scan cs.toList).1 (scan cs.toList).2
      (v.indices.map indexValue).toArray es ps = .ok (a.verdict v) := by
  unfold VerifyCellKzgProofBatch.equation
  dsimp only
  rw [h.pg,h.cg,h.shiftsOK,← h.powersOK]
  simp only [bind,Except.bind]
  erw [combine_ok (h.lengths .proofs)]
  rw [← h.totalsOK]
  erw [combine_ok (h.lengths .commitments),h.sumOK]
  dsimp only
  erw [combine_ok (h.lengths .interpolant),combine_ok (h.lengths .scaled)]
  rfl

theorem Valid.reference (h : Valid v cs es ps a) :
    VerifyCellKzgProofBatch.reference v = (0,some (a.verdict v)) :=
  (reference_pairing v h.space h.cells h.proofs h.indices h.valid cs es ps h.commitmentsOK
    h.cellsOK h.proofsOK _).mpr h.equation
end Values

theorem Parsed.values (h : Parsed v cs es ps) : ∃ a, Values.Valid v cs es ps a := by
  obtain ⟨⟨cg,cgOK⟩,⟨pg,pgOK⟩⟩ := h.points
  obtain ⟨shifts,shiftOK⟩ := h.shifts
  let indices := (v.indices.map indexValue).toArray
  let powers := computePowers (computeVerifyCellKzgProofBatchChallenge
    (scan cs.toList).1 (scan cs.toList).2 indices es ps) indices.size
  obtain ⟨sum,sumOK,width⟩ := h.sum shifts powers
  exact ⟨⟨cg,pg,shifts,sum,powers,weights (scan cs.toList).1.size (scan cs.toList).2 powers⟩,
    h,cgOK,pgOK,shiftOK,rfl,rfl,sumOK,width⟩

/-- No later operation can turn an accepted batch into a parser error,
even for an empty batch or when every commitment repeats. -/
theorem Parsed.pairing (h : Parsed v cs es ps) :
    ∃ result, reference v = (0,some result) ∧
      equation v.setup (scan cs.toList).1 (scan cs.toList).2
        (v.indices.map indexValue).toArray es ps = .ok result := by
  obtain ⟨a,valid⟩ := h.values
  exact ⟨a.verdict v,valid.reference,valid.equation⟩

#print axioms Values.Valid.linear
#print axioms Values.Valid.reference
#print axioms Parsed.values

/-- Possible exits in program order. A false pairing is a successful return. -/
inductive Exit (v : Input) : BitVec 64 × Option Bool → Prop where
  | short (bad : v.capacity < required v.commitments.size) : Exit v (1,none)
  | mismatch (space : required v.commitments.size ≤ v.capacity)
      (bad : v.cells.size ≠ v.commitments.size ∨ v.proofs.size ≠ v.commitments.size ∨
        v.indices.length ≠ v.commitments.size) : Exit v (15,none)
  | index (space : required v.commitments.size ≤ v.capacity)
      (lc : v.cells.size = v.commitments.size) (lp : v.proofs.size = v.commitments.size)
      (li : v.indices.length = v.commitments.size)
      (bad : check v.indices = .cellIndex) : Exit v (16,none)
  | commitment (h : Ready v) {e : KzgError}
      (bad : v.commitments.zipIdx.mapM readCommitment = .error e) : Exit v (13,none)
  | cell (h : Ready v) {cs e} (ok : v.commitments.zipIdx.mapM readCommitment = .ok cs)
      (bad : v.cells.mapM cellToCosetEvals = .error e) : Exit v (10,none)
  | proof (h : Ready v) {cs es e} (ok : v.commitments.zipIdx.mapM readCommitment = .ok cs)
      (cells : v.cells.mapM cellToCosetEvals = .ok es)
      (bad : v.proofs.zipIdx.mapM readProof = .error e) : Exit v (14,none)
  | pairing {cs es ps b} (h : Parsed v cs es ps)
      (result : equation v.setup (scan cs.toList).1 (scan cs.toList).2
        (v.indices.map indexValue).toArray es ps = .ok b) : Exit v (0,some b)

theorem exits (v : Input) (out : BitVec 64 × Option Bool) : Exit v out ↔ reference v = out := by
  constructor
  · intro h
    cases h with
    | short bad => exact BatchResult.short _ bad
    | mismatch space bad => exact mismatch v space bad
    | index space lc lp li bad => exact invalid_index v space lc lp li bad
    | commitment h bad => exact h.commitment_error bad
    | cell h ok bad => exact h.cell_error ok bad
    | proof h ok cells bad => exact h.proof_error ok cells bad
    | pairing h result => exact (reference_pairing v h.space h.cells h.proofs h.indices h.valid
        _ _ _ h.commitmentsOK h.cellsOK h.proofsOK _).mpr result
  rintro rfl
  by_cases short : v.capacity < required v.commitments.size
  · rw [show reference v = (1,none) from BatchResult.short _ short]
    exact .short short
  have space := Nat.le_of_not_lt short
  by_cases bad : v.cells.size ≠ v.commitments.size ∨ v.proofs.size ≠ v.commitments.size ∨
      v.indices.length ≠ v.commitments.size
  · rw [mismatch v space bad]
    exact .mismatch space bad
  simp only [not_or,ne_eq,not_not] at bad
  obtain ⟨lc,lp,li⟩ := bad
  cases valid : check v.indices with
  | cellIndex =>
    rw [invalid_index v space lc lp li valid]
    exact .index space lc lp li valid
  | ok =>
    have h : Ready v := ⟨space,lc,lp,li,valid⟩
    cases co : v.commitments.zipIdx.mapM readCommitment with
    | error => rw [h.commitment_error co]; exact .commitment h co
    | ok cs =>
      cases ce : v.cells.mapM cellToCosetEvals with
      | error => rw [h.cell_error co ce]; exact .cell h co ce
      | ok es =>
        cases pr : v.proofs.zipIdx.mapM readProof with
        | error => rw [h.proof_error co ce pr]; exact .proof h co ce pr
        | ok ps =>
          have parsed : Parsed v cs es ps := ⟨h,co,ce,pr⟩
          obtain ⟨b,eq,result⟩ := parsed.pairing
          rw [eq]
          exact .pairing parsed result

#print axioms exits
#print axioms Parsed.sum
#print axioms Parsed.shifts
#print axioms Parsed.pairing
end Crypto.Kzg.VerifyCellKzgProofBatch
