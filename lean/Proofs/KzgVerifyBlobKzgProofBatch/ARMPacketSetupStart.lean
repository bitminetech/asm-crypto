import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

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

def third (s : State) (out : BitVec 64) : Kind → BitVec 64
  | .flip => s.readReg64 .x2
  | .check => out

structure Start (kind : Kind) (r : Region) (cfg out : BitVec 64) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  config : kind = .flip → s.readReg64 .x19 = cfg
  packet : s.readReg64 .x28 = pairs r
  work : kind = .check → s.readReg64 .x23 = r.base + 8#64
  answer : kind = .check → s.readReg64 .x24 = out
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset kind)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

variable {kind : Kind} {r : Region} {cfg out : BitVec 64} {p : Placement} {base : BitVec 64} {s t : State}

theorem Start.trace (h : Start kind r cfg out p base s) (g : Start kind r cfg out p base t)
    (stack : s.sp = t.sp) :
    log kind p base s = log kind p base t := by
  rw [log,log,same_trace kind s t (h.pc.trans g.pc.symm) stack,stack]

theorem Start.args (h : Start kind r cfg out p base s) :
    arg0 kind s = first r cfg kind ∧ arg1 kind s = second r kind ∧ arg2 kind s = third s out kind := by
  cases kind
  · simp only [arg0,arg1,arg2,first,second,third,h.config rfl,h.packet]
    exact ⟨rfl,Differences.addr r 152 288,trivial⟩
  · simp only [arg0,arg1,arg2,first,second,third,h.work rfl,h.packet,h.answer rfl,BitVec.add_assoc]
    exact ⟨trivial,rfl,trivial⟩

theorem Start.enter (h : Start kind r cfg out p base s) :
    let u := launch kind p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log kind p base s) u ∧
    u.pc = target p (call kind) base ∧ u.readReg64 .lr = link 4 (call kind) base ∧
    u.readReg64 .x0 = first r cfg kind ∧
    u.readReg64 .x1 = second r kind ∧
    u.readReg64 .x2 = third s out kind ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨path,pos,ret,inp,out,dst,sp,mem,live⟩ := run kind base s h.profile h.pc h.code h.live
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem,live⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
