import Proofs.BlsFp12Inverse.CallReady
import Proofs.BlsFp12Inverse.X86InverseStage
import Proofs.BlsFp12Inverse.X86Multiply
import Proofs.BlsFp12Inverse.X86Subtract
import Proofs.BlsFp12Inverse.X86Negate
import Proofs.BlsFp12Inverse.X86Rotate
import Proofs.BlsFp6Mul.X86Equal
import Proofs.BlsFp6Sub.X86Trace
import Proofs.BlsFp6Neg.X86Trace

namespace Crypto.BlsFp12Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)

def childBound : Operation → Nat
  | .multiply .. => BlsFp6Mul.X86_64.traceCount
  | .subtract .. => 396
  | .rotate _ => 308
  | .inverse _ => BlsFp6Inverse.X86_64.instructionBound
  | .negate _ => 293

private theorem rotate_count {s : Cpu} {a : Authority} {trace : BlsFp6MulV.X86_64.Trace}
    (r : BlsFp6MulV.X86_64.Route s a trace) : (trace.events s).length = 308 := by
  have child := r.child.route
  simp only [BlsFp6MulV.X86_64.Trace.events, BlsFp2MulNr.X86_64.Trace.events, List.length_append, List.length_singleton,
    r.entry.event_count, r.high.event_count, r.middle.event_count, r.low.event_count, r.finish.event_count,
    child.prologue.event_count, child.subtract.event_count, child.args.event_count, child.addition.event_count,
    child.setup.event_count, child.copied.event_count, child.epilogue.event_count]
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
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
    have ca := readyL.first
    have cb := readyL.second b rfl
    have da := readyR.first
    have db := readyR.second b rfl
    let one := multiply_invocation c ctxL dst a b left member ca cb
    let two := multiply_invocation d ctxR dst a b right member da db
    obtain ⟨u, e, rs, traceS⟩ := multiply_execution c ctxL dst a b left member ca cb
    obtain ⟨v, f, rt, traceT⟩ := multiply_execution d ctxR dst a b right member da db
    have same : BlsFp6Mul.X86_64.SamePublic one.cpu two.cpu :=
      ⟨pc, sp, arg0 (.target dst) rfl, arg1 (.source a) rfl, arg2 (.source b) rfl, link⟩
    have shared := BlsFp6Mul.X86_64.public_trace one two same traceS traceT
    exact ⟨u, v, e, (BlsFp6Mul.X86_64.call_length traceS).le, rs, shared.symm ▸ rt⟩
  | subtract a b =>
    obtain ⟨es, _, rs, obsS, bs⟩ := Sub.execute c dst a b ctxL left readyL.first (readyL.second b rfl) member
    obtain ⟨et, _, rt, obsT, bt⟩ := Sub.execute d dst a b ctxR right readyR.first (readyR.second b rfl) member
    have same : BlsFp6Sub.X86_64.SamePublic s t :=
      ⟨pc, sp, arg0 (.target dst) rfl, arg1 (.source a) rfl, arg2 (.source b) rfl, link⟩
    have shared := BlsFp6Sub.X86_64.public_trace obsS obsT bs bt same
    exact ⟨_, _, es.events, obsS.count.le, rs, shared.symm ▸ rt⟩
  | negate a =>
    obtain ⟨es, _, rs, obsS, bs⟩ := Neg.execute c dst a ctxL left readyL.first member
    obtain ⟨et, _, rt, obsT, bt⟩ := Neg.execute d dst a ctxR right readyR.first member
    have same : BlsFp6Neg.X86_64.SamePublic s t :=
      ⟨pc, sp, arg0 (.target dst) rfl, arg1 (.source a) rfl, link⟩
    have shared := BlsFp6Neg.X86_64.public_trace obsS obsT bs bt same
    exact ⟨_, _, es.events, obsS.count.le, rs, shared.symm ▸ rt⟩
  | rotate a =>
    obtain ⟨es, obsS, _, rs, bs⟩ := Rotate.execution c dst a left member ctxL readyL.first
    obtain ⟨et, obsT, _, rt, bt⟩ := Rotate.execution d dst a right member ctxR readyR.first
    have same : BlsFp6MulV.X86_64.SamePublic s t :=
      ⟨pc, sp, arg0 (.target dst) rfl, arg1 (.source a) rfl, link⟩
    have shared := BlsFp6MulV.X86_64.public_trace obsS obsT bs bt same
    exact ⟨_, _, es.events s, (rotate_count obsS).le, rs, shared.symm ▸ rt⟩
  | inverse a =>
    have exactSite : (⟨dst, Operation.inverse a⟩ : Site) = inverseSite := beq_iff_eq.mp legal
    have dest : dst = .scratch 1 := congrArg Site.destination exactSite
    have op : a = .scratch 0 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst dst a
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first samePC sameLayout

end Crypto.BlsFp12Inverse.X86_64
