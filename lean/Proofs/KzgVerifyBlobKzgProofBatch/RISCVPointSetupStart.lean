import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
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

structure Start (kind : Kind) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  index : kind = .delta → s.reg 24 = BitVec.ofNat 64 i
  cg : kind = .delta → s.reg 25 = r.base + 532488#64
  cmBase : kind = .delta → s.mem.read64 (s.reg 2+16#64) =
    r.base + BitVec.ofNat 64 (8+(532480+416*n))
  work : kind ≠ .packet → s.reg 18 = r.base + 524328#64
  raw : kind = .packet → s.reg 21 = r.base + 8#64
  pairs : kind = .packet → s.reg 24 = r.base + 524936#64
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset kind)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  read : Crypto.AES128CTR.RISCV64.DataGrants ((ops kind).map core) s

variable {kind : Kind} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start kind r n i p base s) (g : Start kind r n i p base t) (stack : s.reg 2 = t.reg 2) :
    log kind s = log kind t := by
  have pc := h.pc.trans g.pc.symm
  have eq (u : CPU) : log kind u = Crypto.Poly1305.RISCV64.observations (ops kind) u ++
      [[Access.fetch (u.pc + BitVec.ofNat 64 (size kind)) 4]] := by cases kind <;> rfl
  rw [eq,eq,same_trace _ _ _ pc stack,pc]

theorem Start.args (h : Start kind r n i p base s) :
    arg0 kind s = (left r n i kind).base ∧ arg1 kind s = (right r kind).base ∧
    arg2 kind s = (output r n i kind).base := by
  cases kind
  · have work := h.work (by decide)
    simp only [arg0,arg1,arg2,work,BitVec.add_assoc]
    exact ⟨rfl,rfl,rfl⟩
  · have work := h.work (by decide)
    simp only [arg0,arg1,arg2,h.index rfl,h.cg rfl,h.cmBase rfl,work]
    rw [BitVec.add_assoc (r.base) 524328#64]
    exact ⟨indexed r 532480 i,rfl,indexed r (532480+416*n) i⟩
  · have raw := h.raw rfl
    simp only [arg0,arg1,arg2,raw,h.pairs rfl,BitVec.add_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem Start.enter (h : Start kind r n i p base s) :
    let u := launch kind p base s
    Path p base s (log kind s) u ∧
    u.pc = target p (call kind) base ∧ u.reg 1 = link 4 (call kind) base ∧
    u.reg 10 = (left r n i kind).base ∧
    u.reg 11 = (right r kind).base ∧
    u.reg 12 = (output r n i kind).base ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,dst,sp,mem⟩ := run kind base s h.profile h.pc h.code h.entry h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem⟩
#print axioms indexed
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
