import Proofs.BlsFp12Inverse.CallReady
import Proofs.BlsFp12Inverse.X86InverseStage
import Proofs.BlsFp12Inverse.X86Multiply
import Proofs.BlsFp12Inverse.X86Subtract
import Proofs.BlsFp12Inverse.X86Negate
import Proofs.BlsFp12Inverse.X86Rotate
import Proofs.BlsFp6NegStandard.X86Trace

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)

def childBound : Operation → Nat
  | .multiply .. => BlsFp6MulStandard.X86_64.instructionBound
  | .subtract .. => BlsFp6SubStandard.X86_64.stepCount
  | .rotate _ => BlsFp6MulVStandard.X86_64.stepCount
  | .inverse _ => BlsFp6Inverse.X86_64.instructionBound
  | .negate _ => 317

attribute [local irreducible] BlsFp6MulVStandard.X86_64.Trace.events BlsFp6MulVStandard.X86_64.afterChild
  BlsFp6MulVStandard.X86_64.complete BlsFp6NegStandard.X86_64.fullRun

set_option maxRecDepth 24000 in
set_option maxHeartbeats 420000 in
theorem child_pair {base : Val} (c d : Invocation base) {s t : Cpu} {off : Nat}
    (site : Site) (left : Entered c.cpu s site off) (right : Entered d.cpu t site off)
    (ctxL : Context c.cpu s) (ctxR : Context d.cpu t) (member : (site, off) ∈ stages)
    (readyL : Ready (layout c.cpu) (byteView s.mem) site.operation)
    (readyR : Ready (layout d.cpu) (byteView t.mem) site.operation)
    (samePC : c.cpu.rip = d.cpu.rip) (sameLayout : layout c.cpu = layout d.cpu)
    (legal : supportedCall site = true) :
    ∃ a b events, events.length ≤ childBound site.operation ∧
      ChildResult c s a site events ∧ ChildResult d t b site events := by
  have pc : s.rip = t.rip := by rw [left.pc, right.pc, samePC]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [left.sp, right.sp, sameLayout]
  have link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp) := by
    rw [left.continuation, right.continuation, samePC]
  have arg0 (a : Pointer) (h : site.arguments[0]? = some a) :
      s.regs.get .rdi = t.regs.get .rdi := by rw [left.arg0 a h, right.arg0 a h, sameLayout]
  have arg1 (a : Pointer) (h : site.arguments[1]? = some a) :
      s.regs.get .rsi = t.regs.get .rsi := by rw [left.arg1 a h, right.arg1 a h, sameLayout]
  have arg2 (a : Pointer) (h : site.arguments[2]? = some a) :
      s.regs.get .rdx = t.regs.get .rdx := by rw [left.arg2 a h, right.arg2 a h, sameLayout]
  rcases site with ⟨dst, op⟩
  cases op with
  | multiply a b =>
    exact Product.pair c d dst a b legal left right ctxL ctxR member readyL.first (readyL.second b rfl)
      readyR.first (readyR.second b rfl) samePC sameLayout
  | subtract a b =>
    have same : BlsFp6SubStandard.X86_64.SamePublic s t :=
      ⟨sp,arg0 (.source a) rfl,arg1 (.source b) rfl,arg2 (.target dst) rfl,link⟩
    exact Sub.pair c d dst a b member legal left right ctxL ctxR readyL.first (readyL.second b rfl)
      readyR.first (readyR.second b rfl) samePC same
  | negate a =>
    have apart : a.apart dst = true := ((Bool.and_eq_true _ _).mp legal).1
    obtain ⟨es, _, rs, obsS, bs⟩ := Neg.execute c dst a ctxL left apart readyL.first member
    obtain ⟨et, _, rt, obsT, bt⟩ := Neg.execute d dst a ctxR right apart readyR.first member
    have same : BlsFp6NegStandard.X86_64.SamePublic s t :=
      ⟨pc, sp, arg1 (.target dst) rfl, arg0 (.source a) rfl, link⟩
    have shared := BlsFp6NegStandard.X86_64.public_trace obsS obsT bs bt same
    exact ⟨_, _, es.events, obsS.count.le, rs, shared.symm ▸ rt⟩
  | rotate a =>
    have apart : a.apart dst = true := ((Bool.and_eq_true _ _).mp legal).1
    obtain ⟨es, obsS, rs⟩ := Rotate.execute c dst a left ctxL member apart readyL.first
    obtain ⟨et, obsT, rt⟩ := Rotate.execute d dst a right ctxR member apart readyR.first
    have same : BlsFp6MulVStandard.X86_64.SamePublic s t :=
      ⟨pc, sp, arg0 (.source a) rfl, arg1 (.target dst) rfl, link⟩
    have fixed : (anchor c.cpu x86RotateDelta).rip = (anchor d.cpu x86RotateDelta).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 x86RotateDelta) samePC
    have shared : es.events hasADX s = et.events hasADX t := Rotate.together fixed obsS obsT same
    exact ⟨_, _, es.events hasADX s, obsS.cost.le, rs, shared.symm ▸ rt⟩
  | inverse a =>
    have exactSite : (⟨dst, Operation.inverse a⟩ : Site) = inverseSite := beq_iff_eq.mp legal
    have dest : dst = .scratch 1 := congrArg Site.destination exactSite
    have op : a = .scratch 0 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst dst a
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first samePC sameLayout

end Crypto.BlsFp12Inverse.X86_64
