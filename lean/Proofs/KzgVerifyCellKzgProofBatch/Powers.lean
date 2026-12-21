import Proofs.KzgVerifyCellKzgProofBatch.TranscriptEntry
import Proofs.KzgVerifyBlobKzgProofBatch.PowerProgress

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Powers
open EthLib.Base.ByteOrder (toLE toLE_ofLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open BatchInverse (residue scalar_same slot)
open VerifyBlobKzgProofBatch (power first_power read_encode)
open VerifyBlobKzgProofBatch.Weights (power_mul)
open FrInverse (encodeValue encode)
open Table (Prefix Room)

def challenge (v : Input) (p : Prefix) (ys : List CosetEvals) (ps : List KZGProof) :=
  computeVerifyCellKzgProofBatchChallenge p.keys p.places
    (v.indices.map indexValue).toArray ys.toArray ps.toArray

def cell (l : Layout) (v : Input) (i : Nat) := slot (Columns.area l v 5) i

structure Progress (l : Layout) (v : Input) (x : Fr) (i : Nat) (m : Arm64.Memory) : Prop where
  bound : i ≤ v.commitments.size
  scalar : residue m (Transcript.field l v).base = encodeValue x
  values : ∀ j (lt : j < i), residue m (cell l v j).base =
    encodeValue (power x v.commitments.size j (lt.trans_le bound))

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory} {x : Fr} {i j : Nat}

theorem start (result : toLE 32 (residue m (Transcript.field l v).base) = encode x) :
    Progress l v x 0 m := by
  refine ⟨Nat.zero_le _,?_,by intro j lt; omega⟩
  rw [QuotientInDomain.read_scalar,toLE_ofLE] at result
  rw [QuotientInDomain.read_scalar,result,read_encode]

theorem fits (lt : i < v.commitments.size) (l : Layout) :
    32 * i + 32 ≤ (Columns.area l v 5).bytes := by
  change _ ≤ 32 * v.commitments.size
  omega

theorem location (r : Room l v k) (lt : i < v.commitments.size) :
    (cell l v i).Valid ∧ Within (cell l v i) (Columns.area l v 5) ∧
    (Transcript.field l v).Disjoint (cell l v i) := by
  have a := (Columns.usable r.space.valid r.ready 5 (by decide)).valid
  have inside := regionSlice_inside _ _ _ a (fits lt l)
  refine ⟨regionSlice_valid _ _ _ a (fits lt l),inside,?_⟩
  have room := (Transcript.ready r).space
  have dis : (Transcript.field l v).Disjoint (Columns.area l v 5) := by
    apply (Transcript.ready r).separate
    · simp only [Columns.offset,Columns.bytes]; omega
    · simp only [Columns.offset,Columns.bytes]; omega
  exact fun q hit => dis q ⟨hit.1,inside q hit.2⟩

theorem separate (r : Room l v k) (a : j < i) (b : i < v.commitments.size) :
    (cell l v j).Disjoint (cell l v i) :=
  regionSlices_disjoint _ _ _ _ _ (Columns.usable r.space.valid r.ready 5 (by decide)).valid
    (by omega) (fits b l)

theorem Progress.step (h : Progress l v x i m) (r : Room l v k) (lt : i < v.commitments.size)
    (outside : ∀ q, (l.scratch v).Contains q → ¬(cell l v i).Contains q → n.cells q = m.cells q)
    (value : residue n (cell l v i).base = encodeValue (power x v.commitments.size i lt)) :
    Progress l v x (i+1) n := by
  have field := (Transcript.usable r).2
  refine ⟨lt,?_,?_⟩
  · refine (scalar_same field.valid rfl ?_).trans h.scalar
    exact fun q hit => outside q (field.inside q hit) (fun bad => (location r lt).2.2 q ⟨hit,bad⟩)
  intro j hj
  by_cases eq : j = i
  · subst j
    exact value
  · have prior : j < i := by omega
    obtain ⟨valid,inside,_⟩ := location r (lt_trans prior lt)
    refine (scalar_same valid rfl ?_).trans (h.values j prior)
    intro q hit
    exact outside q ((Columns.usable r.space.valid r.ready 5 (by decide)).inside q (inside q hit))
      (fun bad => separate r prior lt q ⟨hit,bad⟩)

theorem Progress.next (h : Progress l v x (i+1) m) (lt : i+1 < v.commitments.size) :
    residue m (cell l v i).base = encodeValue (power x v.commitments.size i (by omega)) ∧
    residue m (Transcript.field l v).base = encodeValue x ∧
    power x v.commitments.size i (by omega) * x = power x v.commitments.size (i+1) lt :=
  ⟨h.values i (Nat.lt_succ_self _),h.scalar,power_mul _ _ _ lt⟩

#print axioms start
#print axioms location
#print axioms separate
#print axioms Progress.step
#print axioms Progress.next
end Crypto.Kzg.VerifyCellKzgProofBatch.Powers
