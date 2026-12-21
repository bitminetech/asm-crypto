import Proofs.KzgVerifyCellKzgProofBatch.Linear
import Proofs.KzgVerifyCellKzgProofBatch.PowerBounds

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open EthLib.Cryptography.Kzg (KzgError KZGProof CosetEvals computePowers)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Table (Prefix Room)
open Powers (Progress challenge)

private theorem mappedList {α β : Type} {f : α → Except KzgError β} {xs : List α}
    {ys : List β} (h : xs.mapM f = .ok ys) {i : Nat} (a : i < xs.length)
    (b : i < ys.length) : f xs[i] = .ok ys[i] := by
  induction xs generalizing ys i with
  | nil => simp at a
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp only [hx,ht,bind,Except.bind,pure,Except.pure,Except.ok.injEq,reduceCtorEq] at h
    subst ys
    cases i with
    | zero => exact hx
    | succ i => exact ih ht (Nat.lt_of_succ_lt_succ a) (Nat.lt_of_succ_lt_succ b)

theorem mapped {α β : Type} {f : α → Except KzgError β} {xs : List α}
    {ys : Array β} (h : xs.toArray.mapM f = .ok ys) {i : Nat} (a : i < xs.length)
    (b : i < ys.size) : f xs[i] = .ok ys[i] := by
  rw [List.mapM_toArray] at h
  cases ht : xs.mapM f with
  | error e => rw [ht] at h; contradiction
  | ok zs =>
    rw [ht] at h
    have eq : zs.toArray = ys := Except.ok.inj h
    subst ys
    simpa using mappedList ht a (by simpa using b)

variable {l : Layout} {v : Input} {k : Stack} {m t : Arm64.Memory} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {a : Values}

theorem proofData (l : Layout) (v : Input) (kept : Nat) :
    (proofs.request l v kept).data = Columns.area l v 3 := by
  change points l v kept proofs = _
  unfold points Columns.area
  simp only [Columns.bytes,Columns.offset]
  congr 1
  omega

theorem proofTable (l : Layout) (v : Input) (kept : Nat) :
    (proofs.request l v kept).table = Columns.area l v 5 := by
  change BatchImages.Workspace.slot (l.scratch v) (278528 + 2352*v.commitments.size)
    (32*v.commitments.size) = _
  simp only [Columns.area,Columns.bytes,Columns.offset]
  congr 1
  omega

theorem proofSlot (l : Layout) (v : Input) (i : Nat) :
    pointSlot (Columns.area l v 3) i = (ProofRows.row l v i).output := by
  have eq : (ProofRows.row l v i).array = Columns.area l v 3 :=
    PointRow.make_array l v true i 0
  rw [← eq]
  refine congrArg (fun b => Crypto.Baseline.Region.mk b 144) ?_
  · change (ProofRows.row l v i).array.base + BitVec.ofNat 64 (144 * i) = _
    rw [BitVec.add_comm,BitVec.ofNat_mul,BitVec.mul_comm]
    exact (ProofRows.row l v i).output_base

structure Data (k : Linear) (l : Layout) (v : Input) (a : Values) (m : Arm64.Memory) : Prop where
  point : ∀ i (hi : i < (a.terms v k).1.size),
    HasPoint m (pointSlot (k.request l v a.points.size).data i) (a.terms v k).1[i]
  scalar : ∀ i (hi : i < (a.terms v k).2.size),
    Fft.cells (k.request l v a.points.size).table m i = FrInverse.encodeValue (a.terms v k).2[i]

theorem data (r : Room l v k) (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (checked : ProofRows.Checked l v p ys ps m) (held : Unchanged m t (Columns.area l v 3))
    (progress : Progress l v (challenge v p ys ps) v.commitments.size t) :
    Data proofs l v a t := by
  obtain ⟨_,len,w⟩ := lengths ok proofs
  constructor
  · intro i hi
    have lt : i < v.commitments.size := hi.trans_eq len
    have bound : i < ps.length := by
      have eq := BatchImages.ArrayLengths.parsed_size _ _ ok.pg
      rw [List.size_toArray] at eq
      exact hi.trans_eq eq
    obtain ⟨x,dec,point⟩ := checked.held i bound
    have eq := mapped ok.pg bound hi
    rw [dec] at eq
    have hx := Except.ok.inj eq
    rw [proofData,proofSlot,← show x = (a.terms v proofs).1[i] from hx]
    refine point.move (same_point (ProofRows.valid r lt).buffer.valid rfl ?_)
    intro q hit
    apply held q
    rw [← proofSlot] at hit
    exact regionSlice_inside _ _ _ (Columns.usable r.space.valid r.ready 3 (by decide)).valid
      (by change 144 * i + 144 ≤ 144*v.commitments.size; omega) q hit
  · intro i hi
    have lt : i < v.commitments.size := hi.trans_eq w
    have pow : a.powers = computePowers (challenge v p ys ps) v.commitments.size := by
      simpa only [challenge,Table.Prefix.keys,Table.Prefix.places,List.toList_toArray,
        List.size_toArray,List.length_map,ok.indices] using ok.powersOK
    rw [proofTable]
    change _ = FrInverse.encodeValue (a.powers[i]'hi)
    change i < a.powers.size at hi
    generalize a.powers = arr at hi pow ⊢
    subst arr
    exact progress.values i lt

#print axioms mapped
#print axioms proofData
#print axioms proofTable
#print axioms proofSlot
#print axioms data
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
