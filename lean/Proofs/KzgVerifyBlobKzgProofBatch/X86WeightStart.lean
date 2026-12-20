import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightCall
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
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
open Transcript (randomSlot random_base)
open Weights (array cell left right shifted previous z_input zs)

structure Start (products : Bool) (r : Region) (n i : Nat) (p : Placement) (base : BitVec 64) (adx : Bool) (rights : Authority) (s : Cpu) : Prop where
  positive : products = false → 0 < i
  index : s.regs.get .rax = BitVec.ofNat 64 i
  powers : s.mem.readSize .q (s.regs.get .rsp+32#64) = (array r n false).base
  data : products = true → s.mem.readSize .q (s.regs.get .rsp+16#64) = (zs r n).base
  output : products = true → s.mem.readSize .q (s.regs.get .rsp+40#64) = (array r n true).base
  scratch : products = false → s.regs.get .r14 = r.base + 8#64
  placed : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (offset products)
  image : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base rights
  live : s.ms = none
  ready : Ready rights s (ops products)
  can : canonical (target p (call products) base) = true
  push : PermittedAccesses rights (execute (ops products) s) (Calls.call p (call products)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint r

variable {products : Bool} {r : Region} {n i : Nat} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu}

theorem Start.trace (h : Start products r n i p base adx rights s) (g : Start products r n i p base adx other t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    fullLog products p s = fullLog products p t := by
  have pc := h.pc.trans g.pc.symm
  rw [fullLog,fullLog,same_trace _ _ _ h.live g.live pc stack,pc,Calls.callPush,Calls.callPush,stack]

theorem Start.args (h : Start products r n i p base adx rights s) :
    arg0 products s = (left r n i products).base ∧ arg1 products s = (right r n i products).base ∧
    arg2 products s = (cell r n i products).base := by
  have idx := h.index
  have pw := h.powers
  cases products
  · have scratch := h.scratch rfl
    simp only [arg0,arg1,arg2,Bool.false_eq_true,if_false] at idx pw ⊢
    rw [idx,pw,scratch,random_base,shifted]
    have prev := previous r n (h.positive rfl)
    rw [BitVec.sub_eq_add_neg] at prev
    exact ⟨prev,rfl,rfl⟩
  · have data := h.data rfl
    have out := h.output rfl
    simp only [arg0,arg1,arg2,if_true] at idx pw ⊢
    rw [idx,pw,data,out,shifted,shifted,z_input]
    exact ⟨rfl,rfl,rfl⟩

theorem Start.enter (h : Start products r n i p base adx rights s) :
    let u := launch products p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog products p s) u ∧
    u.rip = target p (call products) base ∧ u.mem.readSize .q (PointArgs.sp u) = link 5 (call products) base ∧
    u.regs.get .rdi = (left r n i products).base ∧
    u.regs.get .rsi = (right r n i products).base ∧
    u.regs.get .rdx = (cell r n i products).base ∧
    PointArgs.sp u = PointArgs.sp s - 8#64 ∧
    u.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (link 5 (call products) base) ∧ u.ms = none := by
  obtain ⟨path,pos,sp,inp,out,dst,mem,live⟩ :=
    run products adx base s rights h.placed h.pc h.image h.text h.live h.ready h.can h.push
  refine ⟨path,pos,?_,inp.trans h.args.1,out.trans h.args.2.1,dst.trans h.args.2.2,sp,mem,live⟩
  · rw [mem,sp,Crypto.X86_64.read64_write64]
#print axioms Start.trace
#print axioms Start.args
#print axioms Start.enter
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
