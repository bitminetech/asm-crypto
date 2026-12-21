import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeMapped
import Proofs.KzgCellChallenge.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified

def target (c : Context) := CellRoutine.target call c.base

structure Site (c : Context) (s : State) : Prop where
  aligned : (target c).toNat % 16 = 0
  stackAligned : (s.sp).toNat % 16 = 0
  room : 96 ≤ s.sp.toNat
  link : (s.readReg64 .lr).toNat % 4 = 0

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry}

theorem Launch.fields (h : Launch c l v u p ys ps s) :
    (launch c s).readReg64 .x0 = (Transcript.record l v).base ∧
    (launch c s).readReg64 .x1 = (Columns.area l v 9).base ∧
    (launch c s).readReg64 .x2 = (Transcript.field l v).base ∧
    (launch c s).sp = s.sp ∧
    (launch c s).readReg64 .lr = CellRoutine.link 4 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.effect
  exact ⟨a,b,d,keep.1,rfl⟩

structure Invocation (c : Context) (l : Layout) (v : Input) (u : State) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (es : Array CellChallenge.Entry) (s : State) : Prop where
  path : Launch c l v u p ys ps s
  site : Site c (launch c s)
  mapped : Mapped l v
  content : Transcript.Content v p ys.toArray ps.toArray es

namespace Invocation
variable (h : Invocation c l v u p ys ps es s)

include h in
theorem prepared : Transcript.Prepared l v p ys.toArray ps.toArray es (launch c s).mem :=
  h.path.prepared h.mapped h.content

def entry (h : Invocation c l v u p ys ps es s) : Crypto.Kzg.CellChallenge.ARM64.Qualified.Entry (target c) where
  cpu := launch c s
  args := Transcript.args p es
  request := Transcript.layout l v p es
  requestAddress := h.path.fields.1.trans (Transcript.record_base l v)
  encoded := h.prepared.encoded
  bounded := by simpa only [Transcript.args,Array.size_map] using h.prepared.bound
  extent := CellChallenge.scratchBytes p.keys.size es.size
  accessible := by
    rw [h.path.fields.2.1]
    exact (h.content.fit h.path.done.state.table.room h.path.done.state.table.stored.valid.count).1
  header := (h.content.fit h.path.done.state.table.room h.path.done.state.table.stored.valid.count).2
  headerValue := by
    rw [h.path.fields.2.1]
    exact h.prepared.size
  pc := rfl
  stackAligned := h.site.stackAligned
  baseAligned := h.site.aligned
  returnAligned := h.site.link
  running := h.path.effect.1.2.2.2.2.2.2.2.2.2.trans h.path.done.live
  available := h.site.room

theorem enough : h.entry.need ≤ h.entry.extent := by
  change CellChallenge.scratchBytes (p.keys.map EthLib.Cryptography.Kzg.KZGCommitment.bytes).size es.size ≤
    CellChallenge.scratchBytes p.keys.size es.size
  rw [Array.size_map]

theorem same (g : Invocation c l v w p ys ps es t) (sp : s.sp = t.sp) :
    Crypto.Kzg.CellChallenge.ARM64.Qualified.Public h.entry g.entry := by
  obtain ⟨_,a,b,d,e⟩ := h.path.fields
  obtain ⟨_,a',b',d',e'⟩ := g.path.fields
  refine ⟨b.trans b'.symm,rfl,a.trans a'.symm,rfl,?_,e.trans e'.symm,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact d.trans (sp.trans d'.symm)

#print axioms Launch.fields
#print axioms prepared
#print axioms entry
#print axioms enough
#print axioms same
end Invocation
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
