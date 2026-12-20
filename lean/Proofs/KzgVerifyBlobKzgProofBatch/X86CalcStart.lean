import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RowHeader

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

open Block (family replay_sequence)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

structure Start (eval : Bool) (l : Layout) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  frame : Frame l s
  valid : l.row.Valid
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset eval)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops eval)
  can : canonical (target p (call eval) base) = true
  push : PermittedAccesses rights (execute (ops eval) s) (Calls.call p (call eval)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint l.row.scratch

variable {eval : Bool} {l : Layout} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start eval l p base adx rights s) (g : Start eval l p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog eval p s = fullLog eval p t := by
  have pc := h.pc.trans g.pc.symm
  have work := h.frame.scratch.trans g.frame.scratch.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack work,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.challenge (h : Start false l p base adx rights s) :
    let t := launch false p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog false p s) t ∧
    t.rip = target p (call false) base ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    Hash.Args l (s.regs.get .rsp - 8#64) t ∧
    l.row.Header (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) (capacity false) ∧ t.ms = none ∧
    t.mem.readSize .q (PointArgs.sp t) = link 5 (call false) base := by
  obtain ⟨path,pos,stack,info,mem,alive⟩ := Calculate.challenge adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push h.frame
  refine ⟨path,pos,stack,info,?_,alive,?_⟩
  · rw [mem,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_write64]
    exact BlobRow.header_push h.valid _ _ _ _ h.safe h.free
  · rw [mem,stack,Crypto.X86_64.read64_write64]

theorem Start.evaluate (h : Start true l p base adx rights s) :
    let t := launch true p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog true p s) t ∧
    t.rip = target p (call true) base ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    Evaluate.X86_64.request t = l.row.evaluation ∧
    l.row.Header (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) (capacity true) ∧ t.ms = none ∧
    t.mem.readSize .q (PointArgs.sp t) = link 5 (call true) base := by
  obtain ⟨path,pos,stack,info,mem,alive⟩ := Calculate.evaluate adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push h.frame
  refine ⟨path,pos,stack,info,?_,alive,?_⟩
  · rw [mem,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_write64]
    exact BlobRow.header_push h.valid _ _ _ _ h.safe h.free
  · rw [mem,stack,Crypto.X86_64.read64_write64]

#print axioms Start.trace
#print axioms Start.challenge
#print axioms Start.evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
