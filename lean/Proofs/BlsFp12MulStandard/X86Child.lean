import Proofs.BlsFp12MulStandard.CallReady
import Proofs.BlsFp12MulStandard.X86Multiply
import Proofs.BlsFp12MulStandard.X86Subtract
import Proofs.BlsFp12MulStandard.X86Add
import Proofs.BlsFp12MulStandard.X86Rotate
import Proofs.BlsFp6NegStandard.X86Trace

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)

def childBound : Operation → Nat
  | .multiply .. => BlsFp6MulStandard.X86_64.instructionBound
  | .subtract .. => BlsFp6SubStandard.X86_64.stepCount
  | .add .. => BlsFp6AddStandard.X86_64.stepCount
  | .rotate _ => BlsFp6MulVStandard.X86_64.stepCount


attribute [local irreducible] BlsFp6MulVStandard.X86_64.Trace.events BlsFp6MulVStandard.X86_64.afterChild
  BlsFp6MulVStandard.X86_64.complete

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
  | add a b =>
    have same : BlsFp6AddStandard.X86_64.SamePublic s t :=
      ⟨sp,arg0 (.source a) rfl,arg1 (.source b) rfl,arg2 (.target dst) rfl,link⟩
    exact Add.pair c d dst a b member legal left right ctxL ctxR readyL.first (readyL.second b rfl)
      readyR.first (readyR.second b rfl) samePC same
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

end Crypto.BlsFp12MulStandard.X86_64
