import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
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
open Differences (neg scalar tmp multiple dest cm)


open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Differences (pairs)

def first (r : Region) (cfg : BitVec 64) : Kind → BitVec 64
  | .flip => setupAddress cfg
  | .check => pairs r

def second (r : Region) : Kind → BitVec 64
  | .flip => (slot r 525080 288).base
  | .check => (slot r 525800 4608).base

def third (s : Cpu) (out : BitVec 64) : Kind → BitVec 64
  | .flip => s.regs.get .rdx
  | .check => out

structure Start (kind : Kind) (r : Region) (cfg out : BitVec 64) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  config : kind = .flip → s.regs.get .rbx = cfg
  packet : s.regs.get .r12 = pairs r
  work : kind = .check → s.regs.get .r14 = r.base + 8#64
  answer : kind = .check → s.regs.get .r15 = out
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset kind)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops kind)
  can : canonical (target p (call adx kind) base) = true
  push : PermittedAccesses rights (execute (ops kind) s) (Calls.call p (call adx kind)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint r

variable {kind : Kind} {r : Region} {cfg out : BitVec 64} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start kind r cfg out p base adx rights s) (g : Start kind r cfg out p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog adx kind p s = fullLog adx kind p t := by
  have pc := h.pc.trans g.pc.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.args (h : Start kind r cfg out p base adx rights s) :
    arg0 kind s = first r cfg kind ∧ arg1 kind s = second r kind ∧ arg2 kind s = third s out kind := by
  cases kind
  · simp only [arg0,arg1,arg2,first,second,third,h.config rfl,h.packet]
    exact ⟨rfl,Differences.addr r 152 288,trivial⟩
  · simp only [arg0,arg1,arg2,first,second,third,h.work rfl,h.packet,h.answer rfl,BitVec.add_assoc]
    exact ⟨trivial,rfl,trivial⟩

theorem Start.enter (h : Start kind r cfg out p base adx rights s) :
    let u := launch adx kind p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog adx kind p s) u ∧
    u.rip = target p (call adx kind) base ∧ u.mem.readSize .q (PointArgs.sp u) = link 5 (call adx kind) base ∧
    u.regs.get .rdi = first r cfg kind ∧
    u.regs.get .rsi = second r kind ∧
    u.regs.get .rdx = third s out kind ∧
    PointArgs.sp u = PointArgs.sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (link 5 (call adx kind) base) ∧ u.ms = none := by
  obtain ⟨path,pos,sp,inp,out,dst,mem,live⟩ :=
    run kind adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push
  refine ⟨path,pos,?_,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem,live⟩
  · rw [mem,sp,Crypto.X86_64.read64_write64]
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
