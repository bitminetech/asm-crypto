import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DeltaArgs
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

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Differences (neg scalar)

def left (r : Region) (n i : Nat) (first : Bool) :=
  if first then Column.ys.cell r n i else neg r
def right (r : Region) (first : Bool) := if first then neg r else scalar r

structure Start (first : Bool) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  index : first = true → s.regs.get .rax = BitVec.ofNat 64 i
  ys : first = true → s.mem.readSize .q (s.regs.get .rsp+24#64) = (slot r (532480+320*n) (32*n)).base
  work : s.regs.get .r14 = r.base + 8#64
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset first)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops first)
  can : canonical (target p (call first) base) = true
  push : PermittedAccesses rights (execute (ops first) s) (Calls.call p (call first)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint r

variable {first : Bool} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start first r n i p base adx rights s) (g : Start first r n i p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog first p s = fullLog first p t := by
  have pc := h.pc.trans g.pc.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.args (h : Start first r n i p base adx rights s) :
    arg0 first s = (left r n i first).base ∧ arg1 first s = (right r first).base := by
  have work := h.work
  have off : r.base + 8#64 + 524784#64 = (neg r).base := by
    change r.base + 8#64 + 524784#64 = r.base + 524792#64
    rw [BitVec.add_assoc]
    rfl
  cases first
  · simp only [arg0,arg1,left,right,Bool.false_eq_true,if_false,work,off,true_and]
    change r.base + 8#64 + 524320#64 = r.base + 524328#64
    rw [BitVec.add_assoc];rfl
  · have idx := h.index rfl
    have ys := h.ys rfl
    simp only [arg0,arg1,left,right,if_true,work,off,idx,ys,and_true]
    exact BlobRow.scalar_base ⟨r,r,0,n,i⟩ (532480+320*n)

theorem Start.enter (h : Start first r n i p base adx rights s) :
    let u := launch first p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog first p s) u ∧
    u.rip = target p (call first) base ∧ u.mem.readSize .q (PointArgs.sp u) = link 5 (call first) base ∧
    u.regs.get .rdi = (left r n i first).base ∧
    u.regs.get .rsi = (right r first).base ∧
    PointArgs.sp u = PointArgs.sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (link 5 (call first) base) ∧ u.ms = none := by
  obtain ⟨path,pos,sp,inp,out,mem,live⟩ :=
    run first adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push
  refine ⟨path,pos,?_,inp.trans h.args.1,out.trans h.args.2,sp,mem,live⟩
  · rw [mem,sp,Crypto.X86_64.read64_write64]
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DeltaArgs
