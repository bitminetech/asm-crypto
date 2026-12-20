import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Differences (neg scalar)

def left (r : Region) (n i : Nat) (first : Bool) :=
  if first then Column.ys.cell r n i else neg r
def right (r : Region) (first : Bool) := if first then neg r else scalar r

structure Start (first : Bool) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  index : first = true → s.readReg64 .x26 = BitVec.ofNat 64 i
  ys : first = true → s.mem.read64 (s.sp+24#64) = (slot r (532480+320*n) (32*n)).base
  work : s.readReg64 .x28 = (scalar r).base
  read : Granted first s
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset first)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

variable {first : Bool} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {s t : State}

theorem Start.trace (h : Start first r n i p base s) (g : Start first r n i p base t)
    (stack : s.sp = t.sp) :
    log first p base s = log first p base t := by
  rw [log,log,same_trace first s t h.read g.read (h.pc.trans g.pc.symm) stack,stack]

theorem Start.args (h : Start first r n i p base s) :
    arg0 first s = (left r n i first).base ∧ arg1 first s = (right r first).base := by
  have work := h.work
  have off : (scalar r).base + 464#64 = (neg r).base := by
    change r.base + 524328#64 + 464#64 = r.base + 524792#64
    rw [BitVec.add_assoc]
    rfl
  cases first
  · simp only [arg0,arg1,left,right,Bool.false_eq_true,if_false,work,off,true_and]
  · have idx := h.index rfl
    have ys := h.ys rfl
    simp only [arg0,arg1,left,right,if_true,work,off,idx,ys,and_true]
    exact BlobRow.scalar_base ⟨r,r,0,n,i⟩ (532480+320*n)

theorem Start.enter (h : Start first r n i p base s) :
    let u := launch first p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log first p base s) u ∧
    u.pc = target p (call first) base ∧ u.readReg64 .lr = link 4 (call first) base ∧
    u.readReg64 .x0 = (left r n i first).base ∧
    u.readReg64 .x1 = (right r first).base ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨path,pos,ret,inp,out,sp,mem,live⟩ := run first base s h.profile h.pc h.code h.live h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2,sp,mem,live⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
