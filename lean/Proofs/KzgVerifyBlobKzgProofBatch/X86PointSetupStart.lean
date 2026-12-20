import Proofs.KzgVerifyBlobKzgProofBatch.X86PointSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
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

def left (r : Region) (n i : Nat) : Kind → Region
  | .mul => tmp r
  | .delta => Addition.left r n i false
  | .packet => Addition.left r n i true

def right (r : Region) : Kind → Region
  | .mul => scalar r
  | .delta => multiple r
  | .packet => Addition.right r true

def output (r : Region) (n i : Nat) : Kind → Region
  | .mul => multiple r
  | .delta => dest r n i
  | .packet => Addition.result r n i true

theorem indexed (r : Region) (off i : Nat) :
    (r.base + BitVec.ofNat 64 (8 + off)) + BitVec.ofNat 64 i * 144#64 =
      r.base + BitVec.ofNat 64 (8 + (off + 144 * i)) := by
  rw [← Nat.add_assoc,BitVec.ofNat_add (n := 64),BitVec.ofNat_add,BitVec.ofNat_mul]
  bv_omega

structure Start (kind : Kind) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  index : kind = .delta → s.mem.readSize .q (s.regs.get .rsp+80#64) = BitVec.ofNat 64 i
  cg : kind = .delta → s.mem.readSize .q (s.regs.get .rsp) = r.base + 532488#64
  cmBase : kind = .delta → s.mem.readSize .q (s.regs.get .rsp+48#64) =
    r.base + BitVec.ofNat 64 (8+(532480+416*n))
  work : s.regs.get .r14 = r.base + 8#64
  pairs : kind = .packet → s.regs.get .r12 = r.base + 524936#64
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset kind)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops kind)
  can : canonical (target p (call kind) base) = true
  push : PermittedAccesses rights (execute (ops kind) s) (Calls.call p (call kind)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint r

variable {kind : Kind} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start kind r n i p base adx rights s) (g : Start kind r n i p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog kind p s = fullLog kind p t := by
  have pc := h.pc.trans g.pc.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.args (h : Start kind r n i p base adx rights s) :
    arg0 kind s = (left r n i kind).base ∧ arg1 kind s = (right r kind).base ∧
    arg2 kind s = (output r n i kind).base := by
  cases kind
  · have work := h.work
    simp only [arg0,arg1,arg2,work,BitVec.add_assoc]
    exact ⟨rfl,rfl,rfl⟩
  · have work := h.work
    simp only [arg0,arg1,arg2,h.index rfl,h.cg rfl,h.cmBase rfl,work]
    rw [BitVec.add_assoc (r.base) 8#64]
    exact ⟨indexed r 532480 i,rfl,indexed r (532480+416*n) i⟩
  · have raw := h.work
    simp only [arg0,arg1,arg2,raw,h.pairs rfl,BitVec.add_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem Start.enter (h : Start kind r n i p base adx rights s) :
    let u := launch kind p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog kind p s) u ∧
    u.rip = target p (call kind) base ∧ u.mem.readSize .q (PointArgs.sp u) = link 5 (call kind) base ∧
    u.regs.get .rdi = (left r n i kind).base ∧
    u.regs.get .rsi = (right r kind).base ∧
    u.regs.get .rdx = (output r n i kind).base ∧
    PointArgs.sp u = PointArgs.sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (link 5 (call kind) base) ∧ u.ms = none := by
  obtain ⟨path,pos,sp,inp,out,dst,mem,live⟩ :=
    run kind adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push
  refine ⟨path,pos,?_,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem,live⟩
  · rw [mem,sp,Crypto.X86_64.read64_write64]
#print axioms indexed
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
