import Proofs.KzgVerifyBlobKzgProofBatch.RowHeader

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge validateKzgG1Point)
open Crypto.ChaCha20 (readBytes)

variable {r : BlobRow} {m t u : Memory} {b : Blob} {c p : Bytes48} {status : Address}

def Limited (r : BlobRow) (a : Region) (m t : Memory) :=
  ∀ q, r.scratch.Contains q → ¬a.Contains q → t.cells q = m.cells q

theorem Limited.point {d : Column}
    (h : Limited r (d.cell r.scratch r.count r.index) m t) : r.Writes d m t :=
  fun q hit _ => h q hit

theorem Limited.column (h : Limited r r.poly m t) (v : r.Valid) (d : Column)
    {j : Nat} (lt : j < r.count) (q : Address) (hit : (d.cell r.scratch r.count j).Contains q) :
    t.cells q = m.cells q :=
  h q ((Column.usable v.ready lt d).inside _ hit)
    (fun here => Column.early v.ready lt d (x := 0) (l := 131072) (by decide) q ⟨here,hit⟩)

theorem Limited.previous (h : Limited r r.poly m t) (v : r.Valid) :
    Preserves r.scratch r.count r.index m t :=
  fun _ lt d => h.column v d (lt.trans v.range)

theorem Preserves.trans {i n : Nat} {a : Region}
    (l : Preserves a n i m u) (h : Preserves a n i u t) : Preserves a n i m t :=
  fun j lt d q hit => (h j lt d q hit).trans (l j lt d q hit)

structure ThroughEval (r : BlobRow) (b : Blob) (c : Bytes48) (m t : Memory) where
  decoded : Memory
  parsed : Memory
  hashed : Memory
  prepared : Memory
  commitment : PointResult c (Column.cg.cell r.scratch r.count r.index).base decoded 0
  decodeFrame : Limited r (Column.cg.cell r.scratch r.count r.index) m decoded
  parser : r.Parsed b parsed 0
  parseFrame : Limited r r.poly decoded parsed
  challenge : readBytes hashed r.z.base 32 = Challenge.referenceBytes b c
  hashFrame : r.Writes .zs parsed hashed
  header : r.Header hashed prepared 393216
  value : residue t r.y.base = encodeValue (r.evaluation.answer prepared)
  evalFrame : r.Writes .ys hashed t

namespace ThroughEval

theorem operands (h : ThroughEval r b c m t) (v : r.Valid) : r.Inputs b c h.prepared :=
  h.header.inputs v h.parser h.hashFrame h.challenge

theorem previous (h : ThroughEval r b c m t) (v : r.Valid) :
    Preserves r.scratch r.count r.index m t :=
  (((h.decodeFrame.point.previous v).trans (h.parseFrame.previous v)).trans
    (h.hashFrame.previous v)).trans (h.evalFrame.previous v)

theorem values (h : ThroughEval r b c m t) (v : r.Valid) :
    ∃ x, validateKzgG1Point c = .ok x ∧ HasPoint t (Column.cg.cell r.scratch r.count r.index) x ∧
      residue t r.z.base = encodeValue (computeChallenge b ⟨c⟩) := by
  obtain ⟨x,ok,_,holds⟩ := h.commitment.outcome.resolve_right (by rintro ⟨_,_,e⟩;cases e)
  have a : HasPoint h.decoded (Column.cg.cell r.scratch r.count r.index) x :=
    HasPoint.from_value holds (VerifyKzgProof.point_curve ok)
  have next := a.move (same_point (Column.usable v.ready v.range .cg).valid rfl
    (h.parseFrame.column v .cg v.range))
  have kept := h.hashFrame.point v (by decide) next
  exact ⟨x,ok,h.evalFrame.point v (by decide) kept,
    h.evalFrame.advance v (h.hashFrame.inputs v h.parser h.challenge)⟩

theorem finish (h : ThroughEval r b c m t) (v : r.Valid)
    (result : PointResult p (Column.pg.cell r.scratch r.count r.index).base u status)
    (frame : Limited r (Column.pg.cell r.scratch r.count r.index) t u) :
    (status = Check.proof.raw ∧ Rejected b c p .proof) ∨
    (status = 0 ∧ ∃ x : Values, x.Correct b c p ∧ Stored r.scratch r.count r.index u x ∧
      Preserves r.scratch r.count r.index m u) := by
  obtain ⟨cg,hc,point,z⟩ := h.values v
  have data := h.operands v
  rcases result.outcome with ⟨pg,hp,zero,holds⟩|⟨e,hp,raw⟩
  · have writes := frame.point
    refine .inr ⟨zero,⟨cg,pg,computeChallenge b ⟨c⟩,r.evaluation.answer h.prepared⟩,
      ⟨hc,⟨_,data.polynomial,data.answer⟩,rfl,hp⟩,?_,(h.previous v).trans (writes.previous v)⟩
    exact ⟨writes.point v (by decide) point,HasPoint.from_value holds (VerifyKzgProof.point_curve hp),
      writes.scalar v (e := .zs) (by decide) rfl z,
      writes.scalar v (e := .ys) (by decide) rfl h.value⟩
  · exact .inl ⟨raw,.proof hc data.polynomial rfl data.answer hp⟩

end ThroughEval

#print axioms Limited.point
#print axioms Limited.column
#print axioms Limited.previous
#print axioms Preserves.trans
#print axioms ThroughEval.operands
#print axioms ThroughEval.previous
#print axioms ThroughEval.values
#print axioms ThroughEval.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch
