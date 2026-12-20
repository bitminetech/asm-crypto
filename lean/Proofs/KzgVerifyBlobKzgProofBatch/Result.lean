import Proofs.KzgVerifyBlobKzgProofBatch.Challenge
import Reference.KzgVerifyBlobKzgProofBatch
import Reference.KzgG1Lincomb

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 600000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open EthLib.Cryptography.Kzg (KzgError KZGCommitment KZGProof TrustedSetup Blob Bytes48
  blobToPolynomial evaluatePolynomialInEvaluationForm computeChallenge
  computePowers size_computePowers g1LincombPoints verifyKzgProofBatch verifyBlobKzgProofBatch
  bytesToKzgCommitment bytesToKzgProof uncompressG1)
open EthLib.Cryptography.Bls (Fr G1 G2 Fp pairingCheck)
open BatchResult

abbrev Point := G1 Fp
abbrev Batch := Array KZGCommitment × Array Point × Array Fr × Array Fr × Array KZGProof × Array Point
abbrev Item := (Blob × Bytes48 × Bytes48) × Nat

def empty : Batch := (#[],#[],#[],#[],#[],#[])

def Aligned (n : Nat) : Batch → Prop :=
  fun (cs,cg,zs,ys,ps,pg) => cs.size = n ∧ cg.size = n ∧ zs.size = n ∧ ys.size = n ∧ ps.size = n ∧ pg.size = n

def collect : Batch → Item → Except KzgError Batch :=
  fun (cs,cg,zs,ys,ps,pg) ((blob,cb,pb),i) => do
    let c ← match bytesToKzgCommitment cb with
      | .ok c => pure c
      | .error _ => throw (.invalidCommitment (some i))
    let poly ← blobToPolynomial blob
    let z := computeChallenge blob c
    let y ← evaluatePolynomialInEvaluationForm poly z
    let p ← match bytesToKzgProof pb with
      | .ok p => pure p
      | .error _ => throw (.invalidProof (some i))
    let a ← uncompressG1 c.bytes
    let b ← uncompressG1 p.bytes
    return (cs.push c, cg.push a, zs.push z, ys.push y, ps.push p, pg.push b)

private theorem bind_ok {α β : Type} {x : Except KzgError α} {f : α → Except KzgError β}
    {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem collect_size {n : Nat} {a b : Batch} (item : Item)
    (before : Aligned n a) (ok : collect a item = .ok b) : Aligned (n+1) b := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  rcases item with ⟨⟨blob,cb,pb⟩,i⟩
  obtain ⟨sc,sg,sz,sy,sp,sq⟩ := before
  simp only [collect] at ok
  split at ok
  rotate_left
  · cases ok
  obtain ⟨c, _, h⟩ := bind_ok ok
  obtain ⟨poly, _, h⟩ := bind_ok h
  obtain ⟨y, _, h⟩ := bind_ok h
  split at h
  rotate_left
  · cases h
  obtain ⟨p, _, h⟩ := bind_ok h
  obtain ⟨a, _, h⟩ := bind_ok h
  obtain ⟨q, _, h⟩ := bind_ok h
  have eq := Except.ok.inj h
  subst b
  simp [Aligned, sc, sg, sz, sy, sp, sq]

theorem collect_all {n : Nat} (items : List Item) {a b : Batch}
    (before : Aligned n a) (ok : items.foldlM collect a = .ok b) :
    Aligned (n + items.length) b := by
  induction items generalizing a n with
  | nil =>
    have eq : a = b := Except.ok.inj ok
    subst b
    exact before
  | cons i items ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨state, step, done⟩ := bind_ok ok
    rw [List.length_cons, show n + (items.length + 1) = n + 1 + items.length by omega]
    exact ih (collect_size i before step) done

def combine (points : Array Point) (weights : Array Fr) :=
  if points.size = 0 then G1.zero else G1.msm points weights

theorem combine_ok {points : Array Point} {weights : Array Fr} (eq : points.size = weights.size) :
    g1LincombPoints points weights = .ok (combine points weights) := by
  rw [g1LincombPoints, if_neg (not_not.mpr eq)]
  unfold combine
  split <;> rfl

theorem combine_call {points : Array Point} {weights : Array Fr} (eq : points.size = weights.size) :
    G1Lincomb.reference (37160 + 32 * points.size) points weights = (0, some (combine points weights)) := by
  rw [G1Lincomb.reference, if_neg (by unfold G1Lincomb.required; omega), combine_ok eq]

def verdict (setup : TrustedSetup) : Batch → Bool :=
  fun (cs,cg,zs,ys,ps,pg) =>
    let r := Fr.hashToBlsField (Challenge.transcript cs zs ys ps)
    let powers := computePowers r cs.size
    let l1 := combine pg powers
    let l2 := combine pg (Array.zipWith (· * ·) zs powers)
    let differences := Array.zipWith (fun c y => G1.add c (G1.mul G1.generator (-y))) cg ys
    let l3 := combine differences powers
    pairingCheck #[(l1,G1.neg setup.g2Monomial[1]),(G1.add l3 l2,G2.generator)]

def checkBatch (setup : TrustedSetup) : Batch → Except KzgError Bool :=
  fun (cs,cg,zs,ys,ps,pg) => verifyKzgProofBatch setup cs cg zs ys ps pg

theorem verdict_eq (setup : TrustedSetup) {n : Nat} {a : Batch} (aligned : Aligned n a) :
    checkBatch setup a = .ok (verdict setup a) := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨sc,sg,sz,sy,sp,sq⟩ := aligned
  simp only [checkBatch, verifyKzgProofBatch, verdict]
  rw [← Challenge.upstream]
  simp only [sz,sc,sg,sy,sp,sq,ne_eq,not_true_eq_false,if_false]
  let r := Fr.hashToBlsField (Challenge.transcript cs zs ys ps)
  let powers := computePowers r n
  let diffs := Array.zipWith (fun c y => G1.add c (G1.mul G1.generator (-y))) cg ys
  have size : powers.size = n := size_computePowers r n
  have h1 := combine_ok (points := pg) (weights := powers) (sq.trans size.symm)
  have h2 := combine_ok (points := pg) (weights := Array.zipWith (· * ·) zs powers)
      (by simp only [Array.size_zipWith, sz, sq, size, Nat.min_self])
  have h3 := combine_ok (points := diffs) (weights := powers)
      (by simp only [diffs, Array.size_zipWith, sg, sy, size, Nat.min_self])
  dsimp only [powers, r, diffs] at h1 h2 h3
  rw [h1, h2, h3]
  rfl

def rows (v : Input) := (v.blobs.zip (v.commitments.zip v.proofs)).zipIdx

theorem checked (v : Input) (c : v.commitments.size = v.blobs.size) (p : v.proofs.size = v.blobs.size) :
    verifyBlobKzgProofBatch v.setup v.blobs v.commitments v.proofs =
      (rows v).foldlM collect empty >>= checkBatch v.setup := by
  rw [verifyBlobKzgProofBatch, if_neg (not_not.mpr c), if_neg (not_not.mpr p)]
  rfl

theorem reference_pairing (v : Input) (space : required v.blobs.size ≤ v.capacity)
    (c : v.commitments.size = v.blobs.size) (p : v.proofs.size = v.blobs.size)
    (a : Batch) (done : (rows v).foldlM collect empty = .ok a) :
    Aligned v.blobs.size a ∧ reference v = (0, some (verdict v.setup a)) := by
  rw [← Array.foldlM_toList] at done
  have aligned := collect_all (rows v).toList (n := 0) (a := empty)
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ done
  refine ⟨by simpa [rows,c,p] using aligned,?_⟩
  apply (BatchResult.success _ _).mpr
  refine ⟨space,?_⟩
  rw [checked v c p, ← Array.foldlM_toList, done]
  exact verdict_eq _ aligned

#print axioms collect_all
#print axioms combine_call
#print axioms reference_pairing
end Crypto.Kzg.VerifyBlobKzgProofBatch
