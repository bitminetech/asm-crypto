import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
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
open Differences (neg scalar)

def left (r : Region) (n i : Nat) (first : Bool) :=
  if first then Column.ys.cell r n i else neg r
def right (r : Region) (first : Bool) := if first then neg r else scalar r

structure Start (first : Bool) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  index : first = true → s.reg 24 = BitVec.ofNat 64 i
  ys : first = true → s.reg 8 = (slot r (532480+320*n) (32*n)).base
  work : s.reg 18 = (scalar r).base
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset first)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  read : Crypto.AES128CTR.RISCV64.DataGrants ((ops first).map core) s

variable {first : Bool} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start first r n i p base s) (g : Start first r n i p base t) (stack : s.reg 2 = t.reg 2) :
    log first s = log first t := by
  have pc := h.pc.trans g.pc.symm
  have eq (u : CPU) : log first u = Crypto.Poly1305.RISCV64.observations (ops first) u ++
      [[Access.fetch (u.pc + BitVec.ofNat 64 (size first)) 4]] := by cases first <;> rfl
  rw [eq,eq,same_trace _ _ _ pc stack,pc]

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
    rw [BitVec.add_comm]
    exact BlobRow.scalar_base ⟨r,r,0,n,i⟩ (532480+320*n)

theorem Start.enter (h : Start first r n i p base s) :
    let u := launch first p base s
    Path p base s (log first s) u ∧
    u.pc = target p (call first) base ∧ u.reg 1 = link 4 (call first) base ∧
    u.reg 10 = (left r n i first).base ∧
    u.reg 11 = (right r first).base ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,sp,mem⟩ := run first base s h.profile h.pc h.code h.entry h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2,sp,mem⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
