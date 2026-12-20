import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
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

structure Start (kind : Kind) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  index : kind = .delta → s.readReg64 .x26 = BitVec.ofNat 64 i
  cg : kind = .delta → s.mem.read64 s.sp = r.base + 532488#64
  cmBase : kind = .delta → s.mem.read64 (s.sp+48#64) =
    r.base + BitVec.ofNat 64 (8+(532480+416*n))
  work : kind ≠ .packet → s.readReg64 .x28 = r.base + 524328#64
  raw : kind = .packet → s.readReg64 .x23 = r.base + 8#64
  pairs : kind = .packet → s.readReg64 .x28 = r.base + 524936#64
  read : Granted kind s
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset kind)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

variable {kind : Kind} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {s t : State}

theorem Start.trace (h : Start kind r n i p base s) (g : Start kind r n i p base t)
    (stack : s.sp = t.sp) :
    log kind p base s = log kind p base t := by
  rw [log,log,same_trace kind s t h.read g.read (h.pc.trans g.pc.symm) stack,stack]

theorem Start.args (h : Start kind r n i p base s) :
    arg0 kind s = (left r n i kind).base ∧ arg1 kind s = (right r kind).base ∧
    arg2 kind s = (output r n i kind).base := by
  cases kind
  · have work := h.work (by decide)
    simp only [arg0,arg1,arg2,work,BitVec.add_assoc]
    exact ⟨rfl,rfl,rfl⟩
  · have work := h.work (by decide)
    simp only [arg0,arg1,arg2,h.index rfl,h.cg rfl,h.cmBase rfl,work]
    rw [BitVec.add_comm (_ * _),BitVec.add_comm (_ * _),BitVec.add_assoc (r.base) 524328#64]
    exact ⟨indexed r 532480 i,rfl,indexed r (532480+416*n) i⟩
  · have raw := h.raw rfl
    simp only [arg0,arg1,arg2,raw,h.pairs rfl,BitVec.add_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem Start.enter (h : Start kind r n i p base s) :
    let u := launch kind p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log kind p base s) u ∧
    u.pc = target p (call kind) base ∧ u.readReg64 .lr = link 4 (call kind) base ∧
    u.readReg64 .x0 = (left r n i kind).base ∧
    u.readReg64 .x1 = (right r kind).base ∧
    u.readReg64 .x2 = (output r n i kind).base ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨path,pos,ret,inp,out,dst,sp,mem,live⟩ := run kind base s h.profile h.pc h.code h.live h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem,live⟩
#print axioms indexed
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
