import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Baseline (Region)
open Transcript (randomSlot random_base)
open Weights (array cell left right shifted previous z_input zs)

structure Start (products : Bool) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  positive : products = false → 0 < i
  index : s.readReg64 .x26 = BitVec.ofNat 64 i
  powers : (if products then s.mem.read64 (s.sp+32#64) else s.readReg64 .x27) = (array r n false).base
  data : products = true → s.mem.read64 (s.sp+16#64) = (zs r n).base
  output : products = true → s.mem.read64 (s.sp+40#64) = (array r n true).base
  scratch : products = false → s.readReg64 .x23 = r.base + 8#64
  read : Granted products s
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset products)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

variable {products : Bool} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {s t : State}

theorem Start.trace (h : Start products r n i p base s) (g : Start products r n i p base t)
    (stack : s.sp = t.sp) :
    log products p base s = log products p base t := by
  rw [log,log,same_trace products s t h.read g.read (h.pc.trans g.pc.symm) stack,stack]

theorem Start.args (h : Start products r n i p base s) :
    arg0 products s = (left r n i products).base ∧ arg1 products s = (right r n i products).base ∧
    arg2 products s = (cell r n i products).base := by
  have idx := h.index
  have pw := h.powers
  cases products
  · have scratch := h.scratch rfl
    simp only [arg0,arg1,arg2,Bool.false_eq_true,if_false] at idx pw ⊢
    rw [idx,pw,scratch,random_base,shifted]
    have prev := previous r n (h.positive rfl)
    exact ⟨prev,rfl,rfl⟩
  · have data := h.data rfl
    have out := h.output rfl
    simp only [arg0,arg1,arg2,if_true] at idx pw ⊢
    rw [idx,pw,data,out,shifted,shifted,z_input]
    exact ⟨rfl,rfl,rfl⟩

theorem Start.enter (h : Start products r n i p base s) :
    let u := launch products p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log products p base s) u ∧
    u.pc = target p (call products) base ∧ u.readReg64 .lr = link 4 (call products) base ∧
    u.readReg64 .x0 = (left r n i products).base ∧
    u.readReg64 .x1 = (right r n i products).base ∧
    u.readReg64 .x2 = (cell r n i products).base ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨path,pos,ret,inp,out,dst,sp,mem,live⟩ := run products base s h.profile h.pc h.code h.live h.read
  exact ⟨path,pos,ret,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem,live⟩
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
