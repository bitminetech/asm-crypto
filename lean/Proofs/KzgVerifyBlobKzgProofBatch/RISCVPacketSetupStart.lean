import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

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

def third (s : CPU) (out : BitVec 64) : Kind → BitVec 64
  | .flip => s.reg 12
  | .check => out

structure Start (kind : Kind) (r : Region) (cfg out : BitVec 64) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  config : kind = .flip → s.reg 9 = cfg
  packet : s.reg 24 = pairs r
  work : kind = .check → s.reg 21 = r.base + 8#64
  answer : kind = .check → s.reg 22 = out
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset kind)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  read : Crypto.AES128CTR.RISCV64.DataGrants ((ops kind).map core) s

variable {kind : Kind} {r : Region} {cfg out : BitVec 64} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start kind r cfg out p base s) (g : Start kind r cfg out p base t) (stack : s.reg 2 = t.reg 2) :
    log kind s = log kind t := by
  have pc := h.pc.trans g.pc.symm
  have eq (u : CPU) : log kind u = Crypto.Poly1305.RISCV64.observations (ops kind) u ++
      [[Access.fetch (u.pc + BitVec.ofNat 64 (size kind)) 4]] := by cases kind <;> rfl
  rw [eq,eq,same_trace _ _ _ pc stack,pc]

theorem Start.args (h : Start kind r cfg out p base s) :
    arg0 kind s = first r cfg kind ∧ arg1 kind s = second r kind ∧ arg2 kind s = third s out kind := by
  cases kind
  · simp only [arg0,arg1,arg2,first,second,third,h.config rfl,h.packet]
    exact ⟨rfl,Differences.addr r 152 288,trivial⟩
  · simp only [arg0,arg1,arg2,first,second,third,h.work rfl,h.packet,h.answer rfl,BitVec.add_assoc]
    exact ⟨trivial,rfl,trivial⟩

theorem Start.enter (h : Start kind r cfg out p base s) :
    let u := launch kind p base s
    Path p base s (log kind s) u ∧
    u.pc = target p (call kind) base ∧ u.reg 1 = link 4 (call kind) base ∧
    u.reg 10 = first r cfg kind ∧
    u.reg 11 = second r kind ∧
    u.reg 12 = third s out kind ∧
    u.reg 2 = adjust kind s ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,dst,sp,mem⟩ := run kind base s h.profile h.pc h.code h.entry h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup
