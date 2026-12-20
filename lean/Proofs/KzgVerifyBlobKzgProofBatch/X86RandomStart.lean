import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomCall
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.RandomArgs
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
open Transcript (work digest randomSlot random_base)

def source (r : Region) (n : Nat) (reduce : Bool) :=
  if reduce then digest r n else work r n
def destination (r : Region) (n : Nat) (reduce : Bool) :=
  if reduce then randomSlot r else digest r n

structure Start (reduce : Bool) (r : Region) (n : Nat) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  buffer : reduce = false → s.mem.readSize .q (s.regs.get .rsp + 56#64) = (work r n).base
  cursor : s.mem.readSize .q (s.regs.get .rsp + 88#64) = (digest r n).base
  scratch : reduce = true → s.regs.get .r14 = r.base + 8#64
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset reduce)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops reduce)
  can : canonical (target p (call reduce adx) base) = true
  push : PermittedAccesses rights (execute (ops reduce) s) (Calls.call p (call reduce adx)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint r

variable {reduce : Bool} {r : Region} {n : Nat} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start reduce r n p base adx rights s) (g : Start reduce r n p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog reduce adx p s = fullLog reduce adx p t := by
  have pc := h.pc.trans g.pc.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.args (h : Start reduce r n p base adx rights s) :
    arg0 reduce s = (source r n reduce).base ∧ arg1 reduce s = (destination r n reduce).base := by
  constructor
  · cases reduce <;> simp only [arg0,source,Bool.false_eq_true,if_true,if_false]
    · exact h.buffer rfl
    · exact h.cursor
  · cases reduce <;> simp only [arg1,destination,Bool.false_eq_true,if_true,if_false]
    · exact h.cursor
    · exact (congrArg (· + 524288#64) (h.scratch rfl)).trans (random_base r)

theorem Start.enter (h : Start reduce r n p base adx rights s) :
    let u := launch reduce adx p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog reduce adx p s) u ∧
    u.rip = target p (call reduce adx) base ∧ u.mem.readSize .q (PointArgs.sp u) = link 5 (call reduce adx) base ∧
    u.regs.get .rdi = (source r n reduce).base ∧
    u.regs.get .rsi = (destination r n reduce).base ∧
    PointArgs.sp u = PointArgs.sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (link 5 (call reduce adx) base) ∧ u.ms = none := by
  obtain ⟨path,pos,sp,inp,out,mem,live⟩ :=
    run reduce adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push
  refine ⟨path,pos,?_,inp.trans h.args.1,out.trans h.args.2,sp,mem,live⟩
  · rw [mem,sp,Crypto.X86_64.read64_write64]
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.RandomArgs
