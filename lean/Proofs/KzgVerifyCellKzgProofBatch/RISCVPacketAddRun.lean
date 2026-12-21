import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketAdd

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

variable {p : Address} {last : Bool} {xs : Events}
attribute [local irreducible] entered target
structure AddCall (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s : CPU) where
  here : Here c (addition last) l v p s
  child : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Call (target c (addition last))
  cpu : child.cpu = entered c (addition last) s

variable (h : AddCall c last l v p s)
include h in
theorem AddCall.state : AddState c last l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.addState

include h in
theorem AddCall.public (g : AddCall c last l v p t) :
    Crypto.BlsG1Add.Standard.RISCV64.SamePublic h.child.cpu g.child.cpu :=
  ⟨h.state.pc.trans g.state.pc.symm,h.state.bank.sp.trans g.state.bank.sp.symm,
    h.state.first.trans g.state.first.symm,h.state.second.trans g.state.second.symm,
    h.state.dest.trans g.state.dest.symm,h.state.ret.trans g.state.ret.symm⟩

include h in
theorem AddCall.paired (g : AddCall c last l v p t) :
    ∃ log u w, Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run h.child log u ∧
      Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run g.child log w ∧
      log.length = Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.cost := by
  obtain ⟨u,xs,d⟩ := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.run h.child
  obtain ⟨w,ys,e⟩ := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.run g.child
  have eq := d.public e (h.public g)
  subst ys
  exact ⟨_,_,_,d,e,d.length⟩

include h in
theorem AddCall.result (r : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run h.child xs u) :
    AddResult c last l v p h.child.cpu u := by
  have z := h.state
  have b := z.bank
  refine ⟨r.caller.pc.trans z.ret,
    ⟨r.caller.sp.trans b.sp,
      r.caller.saved 2 |>.trans b.key,r.caller.saved 7 |>.trans b.work,
      r.caller.saved 8 |>.trans b.out⟩,
    r.caller.saved 11 |>.trans z.packet,?_,?_⟩
  · rw [← z.first,← z.second,← z.dest]
    exact r.value
  · intro q free away
    have miss : ¬(⟨h.child.cpu.reg 12,144⟩ : Region).Contains q := by
      rw [z.dest,output_region]
      exact away
    exact r.frame q free miss

#print axioms AddCall.state
#print axioms AddCall.public
#print axioms AddCall.paired
#print axioms AddCall.result
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
