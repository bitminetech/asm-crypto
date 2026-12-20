import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptEncode

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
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

open Transcript (source scalar scalar_base)

structure Start (y : Bool) (l : BlobRow) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  idx : Calculate.index s = BitVec.ofNat 64 l.index
  array : s.mem.readSize .q (s.regs.get .rsp + slot y) = (if y then l.ys else l.zs).base
  cursor : s.mem.readSize .q (s.regs.get .rsp + 88#64) = (Transcript.record l.scratch l.count l.index).base
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset y)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops y)
  can : canonical (target p (call y) base) = true
  push : PermittedAccesses rights (execute (ops y) s) (Calls.call p (call y)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint l.scratch

variable {y : Bool} {l : BlobRow} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start y l p base adx rights s) (g : Start y l p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog y p s = fullLog y p t := by
  have pc := h.pc.trans g.pc.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.enter (h : Start y l p base adx rights s) :
    let u := launch y p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog y p s) u ∧
    u.rip = Serializer.target base ∧ u.mem.readSize .q (PointArgs.sp u) = Serializer.link base y ∧
    u.regs.get .rdi = (source l.scratch l.count l.index y).base ∧
    u.regs.get .rsi = (scalar l.scratch l.count l.index y).base ∧
    PointArgs.sp u = PointArgs.sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (Serializer.link base y) ∧ u.ms = none := by
  obtain ⟨path,pos,sp,inp,out,mem,live⟩ :=
    run y adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push
  rw [arg0,h.idx,h.array,BitVec.add_comm] at inp
  rw [arg1,h.cursor,scalar_base] at out
  have ret : link 5 (call y) base = Serializer.link base y := by cases y <;> rfl
  rw [ret] at mem
  refine ⟨path,?_,?_,?_,out,sp,mem,live⟩
  · rw [pos,Serializer.target,BitVec.sub_eq_add_neg];rfl
  · rw [mem,sp,Crypto.X86_64.read64_write64]
  · rw [inp];cases y
    · exact l.z_base
    · exact l.y_base

#print axioms Start.trace
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
