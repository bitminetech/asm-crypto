import Proofs.KzgVerifyCellKzgProofBatch.X86PacketAdd

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

variable {p : Address} {last : Bool} {xs : Events}
attribute [local irreducible] entered target
structure AddCall (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s : Cpu) where
  here : Here c (addition last) l v p s
  child : Crypto.BlsG1Add.Standard.X86_64.Ambient.Call (target c (addition last))
  cpu : child.cpu = entered c (addition last) s
  profile : c.adx = false
  auth : child.authority = c.auth

section
variable (h : AddCall c last l v p s)
include h in
theorem AddCall.state : AddState c last l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.addState

include h in
theorem AddCall.public (g : AddCall c last l v p t) :
    Crypto.BlsG1Add.Standard.X86_64.SamePublic h.child.cpu g.child.cpu :=
  ⟨h.state.pc.trans g.state.pc.symm,h.state.bank.sp.trans g.state.bank.sp.symm,
    h.state.first.trans g.state.first.symm,h.state.second.trans g.state.second.symm,
    h.state.dest.trans g.state.dest.symm,h.state.ret.trans g.state.ret.symm⟩

include h in
theorem AddCall.paired (g : AddCall c last l v p t) :
    ∃ log u w, Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.Run h.child log u ∧
      Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.Run g.child log w ∧
      log.length = Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.cost := by
  obtain ⟨u,xs,d⟩ := Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.run h.child
  obtain ⟨w,ys,e⟩ := Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.run g.child
  have eq := d.public e (h.public g)
  subst ys
  exact ⟨_,_,_,d,e,d.length⟩

include h in
theorem AddCall.result (r : Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.Run h.child xs u) :
    AddResult c last l v p h.child.cpu u := by
  have z := h.state
  have b := z.bank
  refine ⟨r.pc.trans z.ret,
    ⟨by rw [r.sp,b.sp];bv_omega,
      r.saved 0 |>.trans b.key,r.saved 5 |>.trans b.work,r.live⟩,
    r.saved 2 |>.trans z.packet,?_,?_⟩
  · rw [← z.first,← z.second,← z.dest]
    exact r.value
  · intro q free away
    have miss : ¬(⟨h.child.cpu.regs.get .rdx,144⟩ : Region).Contains q := by
      rw [z.dest,output_region]
      exact away
    exact congrArg (fun b : BitVec 8 => (Arm64.Memory.ofFn (fun _ => b)).cells q) (r.frame q free miss)

#print axioms AddCall.state
#print axioms AddCall.public
#print axioms AddCall.paired
#print axioms AddCall.result

end

structure FastAdd (c : Context) (last : Bool) (l : Layout) (v : Input) (p : Address) (s : Cpu) where
  here : Here c (addition last) l v p s
  child : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Call (target c (addition last))
  cpu : child.cpu = entered c (addition last) s
  profile : c.adx = true
  auth : child.authority = c.auth

variable (h : FastAdd c last l v p s)
include h in
theorem FastAdd.state : AddState c last l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.addState

include h in
theorem FastAdd.public (g : FastAdd c last l v p t) :
    Crypto.BlsG1Add.Standard.X86_64.ADX.SamePublic h.child.cpu g.child.cpu :=
  ⟨h.state.pc.trans g.state.pc.symm,h.state.bank.sp.trans g.state.bank.sp.symm,
    h.state.first.trans g.state.first.symm,h.state.second.trans g.state.second.symm,
    h.state.dest.trans g.state.dest.symm,h.state.ret.trans g.state.ret.symm⟩

include h in
theorem FastAdd.paired (g : FastAdd c last l v p t) :
    ∃ log u w, Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run h.child log u ∧
      Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run g.child log w ∧
      log.length = Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost := by
  obtain ⟨u,xs,d⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run h.child
  obtain ⟨w,ys,e⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run g.child
  have eq := d.public e (h.public g)
  subst ys
  exact ⟨_,_,_,d,e,d.length⟩

include h in
theorem FastAdd.result (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run h.child xs u) :
    AddResult c last l v p h.child.cpu u := by
  have z := h.state
  have b := z.bank
  refine ⟨r.pc.trans z.ret,
    ⟨by rw [r.sp,b.sp];bv_omega,
      r.saved 0 |>.trans b.key,r.saved 5 |>.trans b.work,r.live⟩,
    r.saved 2 |>.trans z.packet,?_,?_⟩
  · rw [← z.first,← z.second,← z.dest]
    exact r.value
  · intro q free away
    have miss : ¬(⟨h.child.cpu.regs.get .rdx,144⟩ : Region).Contains q := by
      rw [z.dest,output_region]
      exact away
    exact congrArg (fun b : BitVec 8 => (Arm64.Memory.ofFn (fun _ => b)).cells q) (r.frame q free miss)

#print axioms FastAdd.state
#print axioms FastAdd.public
#print axioms FastAdd.paired
#print axioms FastAdd.result
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
