import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopySetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

structure Entry (r : PointRow) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset r.proof)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running
  idx : s.readReg64 .x26 = BitVec.ofNat 64 r.index
  src : s.readReg64 (source r.proof) = r.input.base
  cursor : s.readReg64 .x28 = (Transcript.record r.scratch r.count r.index).base
  read : ∀ i : Fin 6, s.mem.canRead (r.source.base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 6, s.mem.canWrite ((Transcript.dest r).base + BitVec.ofNat 64 (8 * i.val)) 8 = true

variable {r : PointRow} {p : Placement} {base : BitVec 64} {s t : State}

def prepared (r : PointRow) (s : State) := runDecoded (ops r.proof) s

theorem Entry.enter (h : Entry r p base s) (v : r.Valid) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents (ops r.proof) s) (prepared r s) ∧
    Start r p base (prepared r s) ∧ (prepared r s).sp = s.sp ∧ (prepared r s).mem = s.mem := by
  obtain ⟨src,cur,pos,sp,mem,live⟩ := effect r.proof s
  rw [h.idx,h.src,r.source_base] at src
  rw [h.cursor] at cur
  have dst : (prepared r s).readReg64 .x28 + skip r.proof = (Transcript.dest r).base := by
    rw [prepared,cur];exact Transcript.dest_base r
  refine ⟨PointArgs.sequence (linked _ h.profile) h.pc h.code (live.trans h.live),
    ⟨h.profile,?_,?_,live.trans h.live,src,cur,?_,?_,?_⟩,sp,mem⟩
  · rw [prepared,mem];exact h.code
  · rw [prepared,pos,h.pc,BitVec.add_assoc];cases r.proof <;> rfl
  · rw [prepared,src,mem];exact h.read
  · rw [dst,prepared,mem];exact h.write
  · intro i
    rw [dst,prepared,src];exact Transcript.apart v i i.isLt

def out (r : PointRow) (s : State) := runDecoded (copyFixed48 (skip r.proof)) (prepared r s)
def events (r : PointRow) (s : State) := decodedEvents (ops r.proof) s ++
    decodedEvents (copyFixed48 (skip r.proof)) (prepared r s)

theorem Entry.trace (h : Entry r p base s) (k : Entry r p base t) (v : r.Valid) (sp : s.sp = t.sp) :
    events r s = events r t := by
  obtain ⟨_,a,x,_⟩ := h.enter v
  obtain ⟨_,b,y,_⟩ := k.enter v
  rw [events,events,same_trace _ _ _ (h.pc.trans k.pc.symm) sp,a.trace b (x.trans (sp.trans y.symm))]

theorem Entry.run (h : Entry r p base s) (v : r.Valid) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (events r s) (out r s) ∧
    Transcript.Copied r s.mem (out r s).mem ∧
    (out r s).pc = base + (if r.proof then 548#64 else 484#64) ∧
    (out r s).sp = s.sp ∧ (out r s).status = .Running := by
  obtain ⟨front,a,x,mem⟩ := h.enter v
  obtain ⟨last,data,pc,stack,live,_⟩ := a.run v
  rw [mem] at data
  refine ⟨front.append last,data,?_,stack.trans x,live⟩
  rw [out,pc,a.pc,BitVec.add_assoc];cases r.proof <;> rfl

#print axioms Entry.enter
#print axioms Entry.trace
#print axioms Entry.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy.Setup
