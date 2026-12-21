import Proofs.KzgVerifyCellKzgProofBatch.TranscriptInstall

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice)
open CellChallenge (Entry scratchBytes EncodedRequest ethLibChallenge)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Table (Prefix Room)

variable {l : Layout} {v : Input} {p : Prefix} {es : Array Entry} {k : Stack}
  {m : Arm64.Memory} {ys : Array CosetEvals} {ps : Array KZGProof}

theorem sources (r : Room l v k) (p : Prefix) (raw : l.Contents v m) :
    l.Contents v (prepare l v p m) := by
  have a := (usable r).1
  have b := Columns.usable r.space.valid r.ready 9 (by decide)
  apply raw.keep r.space.valid
  · intro i q hit
    have away := (r.space.valid.stable i).1
    exact frame r p m q (fun x => away q ⟨hit,a.inside q x⟩)
      (fun x => away q ⟨hit,b.inside q ((head_valid r).2 q x)⟩)
  · intro q hit
    have eq : regionSlice (l.scratch v) 0 8 = l.header := by
      simp [Layout.header,Layout.scratch,regionSlice]
    rw [← eq] at hit
    exact frame r p m q (fun x => a.header q ⟨hit,x⟩)
      (fun x => b.header q ⟨hit,(head_valid r).2 q x⟩)

theorem columns (r : Room l v k) (p : Prefix) (m : Arm64.Memory) (i : Nat) (lt : i < 9) :
    Unchanged m (prepare l v p m) (Columns.area l v i) :=
  fun q hit => frame r p m q (fun x => separate r i (by omega) q ⟨x,hit⟩)
    (fun x => Columns.separate r.space.valid r.ready lt (by decide) q ⟨hit,(head_valid r).2 q x⟩)

theorem limit (r : Room l v k) (le : p.keys.size ≤ v.commitments.size)
    (mapped : v.capacity ≤ 2^62) : 48 + 48*p.keys.size + 2112*v.commitments.size < 2^61 := by
  have size : 2097152 + 8192*v.commitments.size ≤ v.capacity := r.ready.space
  omega

structure Prepared (l : Layout) (v : Input) (p : Prefix) (ys : Array CosetEvals)
    (ps : Array KZGProof) (es : Array Entry) (m : Arm64.Memory) : Prop extends Content v p ys ps es where
  encoded : EncodedRequest m (args p es) (layout l v p es)
  size : (m.read64 (Columns.area l v 9).base).toNat = scratchBytes p.keys.size es.size
  bound : 48 + 48*p.keys.size + 2112*es.size < 2^61

theorem Content.prepared (h : Content v p ys ps es) (s : Table.State l v k p m)
    (mapped : v.capacity ≤ 2^62) : Prepared l v p ys ps es (prepare l v p m) := by
  have lt := limit s.room (p.sizes.1.trans s.stored.valid.count) mapped
  have data := sources s.room p s.data
  have kept := s.stored.keep s.room (columns s.room p m 0 (by decide)) (columns s.room p m 1 (by decide))
  exact ⟨h,h.encoded data kept (header s.room p m h.count),by rw [h.count]; exact sized l v p m lt,
    by rw [h.count];exact lt⟩

theorem Prepared.reference (h : Prepared l v p ys ps es m) :
    CellChallenge.reference (args p es).commitments es =
      computeVerifyCellKzgProofBatchChallenge p.keys p.places
        (v.indices.map indexValue).toArray ys ps := by
  rw [CellChallenge.ethLib_reference]
  exact h.toContent.challenge

#print axioms sources
#print axioms columns
#print axioms limit
#print axioms Content.prepared
#print axioms Prepared.reference
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
