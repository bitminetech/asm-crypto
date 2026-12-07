import Proofs.BlsFp12Inverse.CallReady
import Proofs.BlsFp12Inverse.RISCVMultiply
import Proofs.BlsFp12Inverse.RISCVSubtract
import Proofs.BlsFp12Inverse.RISCVNegate
import Proofs.BlsFp12Inverse.RISCVRotate
import Proofs.BlsFp6Mul.RISCVEqual

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations_length)

def childBound : Operation → Nat
  | .multiply .. => BlsFp6Mul.RISCV64.traceCount
  | .subtract .. => 740
  | .rotate _ => 562
  | .inverse _ => BlsFp6Inverse.RISCV64.instructionBound
  | .negate _ => 541

private theorem sub_count (s : CPU) : (BlsFp6Sub.RISCV64.observation s).length = 740 := by
  simp only [BlsFp6Sub.RISCV64.observation, BlsFp2Sub.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem neg_count (s : CPU) : (BlsFp6Neg.RISCV64.observation s).length = 541 := by
  simp only [BlsFp6Neg.RISCV64.observation, BlsFp2Neg.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

open BlsFp6MulV.RISCV64 in
private theorem loop_count (s : CPU) (n : Nat) : (loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

set_option maxRecDepth 20000 in
open BlsFp6MulV.RISCV64 in
private theorem rotate_count (s : CPU) : (observation s).length = 562 := by
  have inner_loop (u : CPU) (n : Nat) : (BlsFp2MulNr.RISCV64.loopObservations u n).length = 6*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [BlsFp2MulNr.RISCV64.loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
      rfl
  simp only [observation, Phase.events, BlsFp2MulNr.RISCV64.observation, inner_loop, loop_count,
    List.length_append, observations_length]
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem child_pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat}
    (site : Site) (left : Entered c.cpu s site off) (right : Entered d.cpu t site off)
    (ctxL : Context c s) (ctxR : Context d t) (even : off % 2 = 0)
    (readyL : Ready (layout c.cpu) s.mem site.operation)
    (readyR : Ready (layout d.cpu) t.mem site.operation)
    (samePC : c.cpu.pc = d.cpu.pc) (sameLayout : layout c.cpu = layout d.cpu)
    (legal : supportedCall site = true) :
    ∃ a b events, events.length ≤ childBound site.operation ∧
      ChildResult c s a site events ∧ ChildResult d t b site events := by
  have pc : s.pc = t.pc := by rw [left.pc, right.pc]; simp only [anchor, samePC]
  have sp : s.reg 2#5 = t.reg 2#5 := by rw [left.pointers.work, right.pointers.work, sameLayout]
  have link : s.reg 1#5 = t.reg 1#5 := by rw [left.link, right.link, samePC]
  have arg0 (a : Pointer) (h : site.arguments[0]? = some a) :
      s.reg 10#5 = t.reg 10#5 := by rw [left.argument0 a h, right.argument0 a h, sameLayout]
  have arg1 (a : Pointer) (h : site.arguments[1]? = some a) :
      s.reg 11#5 = t.reg 11#5 := by rw [left.argument1 a h, right.argument1 a h, sameLayout]
  have arg2 (a : Pointer) (h : site.arguments[2]? = some a) :
      s.reg 12#5 = t.reg 12#5 := by rw [left.argument2 a h, right.argument2 a h, sameLayout]
  rcases site with ⟨dst, op⟩
  cases op with
  | multiply a b =>
    have ca := readyL.first
    have cb := readyL.second b rfl
    have da := readyR.first
    have db := readyR.second b rfl
    let one := multiply_invocation c ctxL dst a b left even ca cb
    let two := multiply_invocation d ctxR dst a b right even da db
    obtain ⟨u, e, rs, traceS⟩ := multiply_execution c ctxL dst a b left even ca cb
    obtain ⟨v, f, rt, traceT⟩ := multiply_execution d ctxR dst a b right even da db
    have same : BlsFp6Mul.RISCV64.SamePublic one.cpu two.cpu :=
      ⟨pc, sp, arg0 (.target dst) rfl, arg1 (.source a) rfl, arg2 (.source b) rfl, link⟩
    have shared := BlsFp6Mul.RISCV64.public_trace one two same traceS traceT
    exact ⟨u, v, e, (BlsFp6Mul.RISCV64.trace_count traceS).le, rs, shared.symm ▸ rt⟩
  | subtract a b =>
    obtain ⟨rs, bs⟩ := Sub.execute c dst a b left ctxL even readyL.first (readyL.second b rfl)
    obtain ⟨rt, bt⟩ := Sub.execute d dst a b right ctxR even readyR.first (readyR.second b rfl)
    have same : BlsFp6Sub.RISCV64.SamePublic s t :=
      ⟨pc, sp, link, arg0 (.target dst) rfl, arg1 (.source a) rfl, arg2 (.source b) rfl⟩
    have shared := BlsFp6Sub.RISCV64.public_trace bs bt same
    exact ⟨_, _, _, (sub_count s).le, rs, shared.symm ▸ rt⟩
  | negate a =>
    obtain ⟨rs, bs⟩ := Neg.execute c dst a left ctxL even readyL.first
    obtain ⟨rt, bt⟩ := Neg.execute d dst a right ctxR even readyR.first
    have same : BlsFp6Neg.RISCV64.SamePublic s t :=
      ⟨pc, sp, link, arg0 (.target dst) rfl, arg1 (.source a) rfl⟩
    have shared := BlsFp6Neg.RISCV64.public_trace bs bt same
    exact ⟨_, _, _, (neg_count s).le, rs, shared.symm ▸ rt⟩
  | rotate a =>
    obtain ⟨rs, bs, obsS⟩ := Rotate.execution c dst a left ctxL even readyL.first
    obtain ⟨rt, bt, obsT⟩ := Rotate.execution d dst a right ctxR even readyR.first
    have same : BlsFp6MulV.RISCV64.SamePublic s t :=
      ⟨pc, sp, arg1 (.source a) rfl, arg0 (.target dst) rfl, link⟩
    have shared := BlsFp6MulV.RISCV64.public_trace bs bt same obsS obsT
    exact ⟨_, _, _, (rotate_count s).le, rs, shared.symm ▸ rt⟩
  | inverse a =>
    have exactSite : (⟨dst, Operation.inverse a⟩ : Site) = inverseSite := beq_iff_eq.mp legal
    have dest : dst = .scratch 1 := congrArg Site.destination exactSite
    have op : a = .scratch 0 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst dst a
    exact inverse_pair c d left right ctxL ctxR even readyL.first readyR.first samePC sameLayout

end Crypto.BlsFp12Inverse.RISCV64
