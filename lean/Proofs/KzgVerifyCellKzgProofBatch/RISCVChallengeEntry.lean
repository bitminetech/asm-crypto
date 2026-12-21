import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeMapped
import Proofs.KzgCellChallenge.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified

def target (c : Context) := CellRoutine.target call c.base

structure Site (c : Context) (s : CPU) : Prop where
  aligned : (target c).toNat % 8 = 0
  stackAligned : (s.reg 2).toNat % 16 = 0
  link : (s.reg 1).toNat % 2 = 0
  code : loaded prefixBytes (target c) s
  placement : ChunkCodePlacement prefixBytes (target c) s.mem
  reads : Loads s

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry}

theorem Launch.fields (h : Launch c l v u p ys ps s) :
    (launch c s).reg 10 = (Transcript.record l v).base ∧
    (launch c s).reg 11#5 = (Columns.area l v 9).base ∧
    (launch c s).reg 12 = (Transcript.field l v).base ∧
    (launch c s).reg 2 = s.reg 2 ∧
    (launch c s).reg 1 = CellRoutine.link 4 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.effect
  have fields (z : CPU) :
      let q := Calls.entered call c.base z
      q.reg 10 = z.reg 10 ∧ q.reg 11 = z.reg 11 ∧ q.reg 12 = z.reg 12 ∧
      q.reg 2 = z.reg 2 ∧ q.reg 1 = CellRoutine.link 4 call c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  obtain ⟨i,j,k,f,g⟩ := fields (cpu s)
  exact ⟨i.trans a,j.trans b,k.trans d,f.trans keep.1,g⟩

structure Invocation (c : Context) (l : Layout) (v : Input) (u : CPU) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (es : Array CellChallenge.Entry) (s : CPU) : Prop where
  path : Launch c l v u p ys ps s
  site : Site c (launch c s)
  mapped : Mapped l v
  content : Transcript.Content v p ys.toArray ps.toArray es

namespace Invocation
variable (h : Invocation c l v u p ys ps es s)

include h in
theorem prepared : Transcript.Prepared l v p ys.toArray ps.toArray es (launch c s).mem :=
  h.path.prepared h.mapped h.content

def entry (h : Invocation c l v u p ys ps es s) : Crypto.Kzg.CellChallenge.RISCV64.Qualified.Entry (target c) where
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
  code := h.site.code
  placement := h.site.placement
  reads := h.site.reads

theorem enough : h.entry.need ≤ h.entry.extent := by
  change CellChallenge.scratchBytes (p.keys.map EthLib.Cryptography.Kzg.KZGCommitment.bytes).size es.size ≤
    CellChallenge.scratchBytes p.keys.size es.size
  rw [Array.size_map]

theorem same (g : Invocation c l v w p ys ps es t) (sp : s.reg 2 = t.reg 2) :
    Crypto.Kzg.CellChallenge.RISCV64.Qualified.Public h.entry g.entry := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
