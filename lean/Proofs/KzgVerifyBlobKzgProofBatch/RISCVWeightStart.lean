import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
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
open Transcript (randomSlot random_base)
open Weights (array cell left right shifted previous z_input zs)

structure Start (products : Bool) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  positive : products = false → 0 < i
  index : (if products then s.reg 24 else s.reg 17) = BitVec.ofNat 64 i
  powers : (if products then s.mem.read64 (s.reg 2) else s.reg 24) = (array r n false).base
  data : products = true → s.reg 27 = (zs r n).base
  output : products = true → s.mem.read64 (s.reg 2+8) = (array r n true).base
  scratch : products = false → s.reg 21 = r.base + 8#64
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset products)
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s
  read : Crypto.AES128CTR.RISCV64.DataGrants ((ops products).map core) s

variable {products : Bool} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Start.trace (h : Start products r n i p base s) (g : Start products r n i p base t) (stack : s.reg 2 = t.reg 2) :
    log products s = log products t := by
  have pc := h.pc.trans g.pc.symm
  have eq (u : CPU) : log products u = Crypto.Poly1305.RISCV64.observations (ops products) u ++
      [[Access.fetch (u.pc + BitVec.ofNat 64 (size products)) 4]] := by cases products <;> rfl
  rw [eq,eq,same_trace _ _ _ pc stack,pc]

theorem Start.args (h : Start products r n i p base s) :
    arg0 products s = (left r n i products).base ∧ arg1 products s = (right r n i products).base ∧
    arg2 products s = (cell r n i products).base := by
  have idx := h.index
  have pw := h.powers
  cases products
  · have scratch := h.scratch rfl
    simp only [arg0,arg1,arg2,Bool.false_eq_true,if_false] at idx pw ⊢
    rw [idx,pw,scratch,random_base,BitVec.add_comm (_ <<< _),shifted]
    have prev := previous r n (h.positive rfl)
    rw [BitVec.sub_eq_add_neg] at prev
    exact ⟨prev,rfl,rfl⟩
  · have data := h.data rfl
    have out := h.output rfl
    simp only [arg0,arg1,arg2,if_true] at idx pw ⊢
    rw [idx,pw,data,out,shifted,shifted,z_input]
    exact ⟨rfl,rfl,rfl⟩

theorem Start.enter (h : Start products r n i p base s) :
    let u := launch products p base s
    Path p base s (log products s) u ∧
    u.pc = target p (call products) base ∧ u.reg 1 = link 4 (call products) base ∧
    u.reg 10 = (left r n i products).base ∧
    u.reg 11 = (right r n i products).base ∧
    u.reg 12 = (cell r n i products).base ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨path,pos,ret,inp,out,dst,sp,mem⟩ := run products base s h.profile h.pc h.code h.entry h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
