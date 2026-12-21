import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeMapped
import Proofs.KzgCellChallenge.X86Equal

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Region)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard

def target (c : Context) := CellRoutine.target call c.base

structure Site (c : Context) (s : Cpu) : Prop where
  aligned : (target c).toNat % 16 = 0
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  dest : canonical (s.rip + 64#64) = true
  direction : s.flags.df = false
  code : loaded prefixBytes (target c) s
  text : CodeAuthority prefixBytes (target c) c.auth
  commitments : Read c.auth (s.regs.get .rdi)
  entries : Read c.auth (s.regs.get .rdi + 16#64)
  capacity : Read c.auth (s.regs.get .rsi)
  linkage : Read c.auth (s.regs.get .rsp)

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry}

theorem Launch.fields (h : Launch c l v u p ys ps s) :
    (launch c s).regs.get .rdi = (Transcript.record l v).base ∧
    (launch c s).regs.get .rsi = (Columns.area l v 9).base ∧
    (launch c s).regs.get .rdx = (Transcript.field l v).base ∧
    (launch c s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (launch c s).mem.readSize .q ((launch c s).regs.get .rsp) = CellRoutine.link 5 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.effect
  simp (config := {decide := true}) [launch,Calls.entered,Regs.get_set_ne,keep.1,
    a,b,d,Crypto.X86_64.read64_write64]

structure Invocation (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (es : Array CellChallenge.Entry) (s : Cpu) : Prop where
  path : Launch c l v u p ys ps s
  site : Site c (launch c s)
  mapped : Mapped l v
  content : Transcript.Content v p ys.toArray ps.toArray es

namespace Invocation
variable (h : Invocation c l v u p ys ps es s)

include h in
theorem prepared : Transcript.Prepared l v p ys.toArray ps.toArray es (byteView (launch c s).mem) :=
  h.path.prepared h.mapped h.content

def entry (h : Invocation c l v u p ys ps es s) : Crypto.Kzg.CellChallenge.X86_64.Guard.Entry (target c) where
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
    rw [h.path.fields.2.1,byteView_read64]
    exact h.prepared.size
  pc := rfl
  stackAligned := h.site.stackAligned
  authority := c.auth
  aligned := h.site.aligned
  returnCanonical := h.site.link
  target := h.site.dest
  direction := h.site.direction
  live := h.path.effect.1.2.2.2.2.2.2.2.trans h.path.done.live
  code := h.site.code
  text := h.site.text
  commitments := h.site.commitments
  entries := h.site.entries
  capacity := h.site.capacity
  linkage := h.site.linkage

theorem enough : h.entry.need ≤ h.entry.extent := by
  change CellChallenge.scratchBytes (p.keys.map EthLib.Cryptography.Kzg.KZGCommitment.bytes).size es.size ≤
    CellChallenge.scratchBytes p.keys.size es.size
  rw [Array.size_map]

theorem same (g : Invocation c l v w p ys ps es t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Crypto.Kzg.CellChallenge.X86_64.Guard.Public h.entry g.entry := by
  obtain ⟨_,a,b,d,e⟩ := h.path.fields
  obtain ⟨_,a',b',d',e'⟩ := g.path.fields
  refine ⟨b.trans b'.symm,rfl,a.trans a'.symm,rfl,?_,e.trans e'.symm,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact d.trans ((congrArg (· - 8#64) sp).trans d'.symm)

#print axioms Launch.fields
#print axioms prepared
#print axioms entry
#print axioms enough
#print axioms same
end Invocation
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
