import Proofs.KzgVerifyBlobKzgProofBatch.X86CopySetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy.Setup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (copySteps)
open PointArgs (sp index src)

structure Entry (r : PointRow) (adx : Bool) (p : Placement) (base : Val) (a : Authority) (s : Cpu) : Prop where
  profile : p ∈ Calls.profiles adx
  text : CodeAuthority (Calls.bytes adx p) base a
  code : loaded (Calls.bytes adx p) base s
  pc : s.rip = base + BitVec.ofNat 64 (offset r.proof)
  live : s.ms = none
  forward : s.flags.df = false
  ready : Ready a s (ops r.proof)
  idx : index r.proof s = BitVec.ofNat 64 r.index
  source : src r.proof s = r.input.base
  cursor : s.mem.readSize .q (sp s + 88#64) = (Transcript.record r.scratch r.count r.index).base
  fetch : ∀ q, DataByte ⟨false, base + BitVec.ofNat 64 (off r.proof), 2⟩ q → canonical q = true ∧ a.executable q
  read : ∀ j < 48, canonical (r.source.base + BitVec.ofNat 64 j) = true ∧
    a.readable (r.source.base + BitVec.ofNat 64 j)
  write : ∀ j < 48, canonical ((Transcript.dest r).base + BitVec.ofNat 64 j) = true ∧
    a.writable ((Transcript.dest r).base + BitVec.ofNat 64 j)

variable {r : PointRow} {adx : Bool} {p : Placement} {base : Val} {a b : Authority} {s t : Cpu}

def prepared (r : PointRow) (s : Cpu) := execute (ops r.proof) s

theorem Entry.enter (h : Entry r adx p base a s) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (eventsFor (ops r.proof) s) (prepared r s) ∧
    Start r adx p base a (prepared r s) ∧ sp (prepared r s) = sp s ∧ (prepared r s).mem = s.mem := by
  obtain ⟨_,path,_,log⟩ := Block.replay_sequence (linked _ adx h.profile) h.pc h.text h.code h.ready
  rw [log] at path
  obtain ⟨src,dst,count,pos,stack,mem,live⟩ := effect r.proof s h.live
  rw [h.idx,h.source,r.source_base] at src
  rw [h.cursor,Transcript.dest_base] at dst
  have pc : (prepared r s).rip = base + BitVec.ofNat 64 (off r.proof) := by
    rw [prepared,pos,h.pc,BitVec.add_assoc];cases r.proof <;> rfl
  refine ⟨path,⟨h.profile,h.text,path.keeps_code h.text h.code,pc,live,?_,count,src,dst,?_,h.read,h.write⟩,stack,mem⟩
  · exact (congrArg (fun x => x.2.2.2.2.2) path.keeps_platform).trans h.forward
  · rw [pc];exact h.fetch

def out (r : PointRow) (s : Cpu) := copySteps (prepared r s) 49

theorem Entry.run (h : Entry r adx p base a s) (v : r.Valid) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (eventsFor (ops r.proof) s) (prepared r s) ∧
    LinkedReplay (PointArgs.family (Calls.bytes adx p) base) a (prepared r s) (trace r base) (out r s) ∧
    Transcript.Copied r (byteView s.mem) (byteView (out r s).mem) ∧
    (out r s).rip = base + (if r.proof then 652#64 else 566#64) ∧
    sp (out r s) = sp s ∧ (out r s).ms = none := by
  obtain ⟨front,g,stack,mem⟩ := h.enter
  obtain ⟨last,done,data⟩ := g.run v
  rw [mem] at data
  refine ⟨front,last,data,?_,?_,done.live⟩
  · rw [out,done.next,g.pc,BitVec.add_assoc];cases r.proof <;> rfl
  · exact (done.other .rsp (by decide) (by decide) (by decide)).trans stack

theorem Entry.trace (h : Entry r adx p base a s) (k : Entry r adx p base b t) (stack : sp s = sp t) :
    eventsFor (ops r.proof) s = eventsFor (ops r.proof) t :=
  same_trace _ _ _ h.live k.live (h.pc.trans k.pc.symm) stack

#print axioms Entry.enter
#print axioms Entry.run
#print axioms Entry.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy.Setup
