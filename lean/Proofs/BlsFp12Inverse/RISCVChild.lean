import Proofs.BlsFp12Inverse.CallReady
import Proofs.BlsFp12Inverse.RISCVMultiply
import Proofs.BlsFp12Inverse.RISCVSubtract
import Proofs.BlsFp12Inverse.RISCVNegate
import Proofs.BlsFp12Inverse.RISCVRotate

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations_length)

def childBound : Operation → Nat
  | .multiply .. => BlsFp6MulStandard.RISCV64.instructionBound
  | .subtract .. => BlsFp6SubStandard.RISCV64.stepCount
  | .rotate _ => BlsFp6MulVStandard.RISCV64.stepCount
  | .inverse _ => BlsFp6Inverse.RISCV64.instructionBound
  | .negate _ => 565

private theorem neg_count (s : CPU) : (BlsFp6NegStandard.RISCV64.observation s).length = 565 := by
  simp only [BlsFp6NegStandard.RISCV64.observation, BlsFp2NegStandard.RISCV64.observation, List.length_append, observations_length]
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
    exact Product.pair c d dst a b legal left right ctxL ctxR even readyL.first (readyL.second b rfl)
      readyR.first (readyR.second b rfl) samePC sameLayout
  | subtract a b =>
    have same : BlsFp6SubStandard.RISCV64.SamePublic s t :=
      ⟨pc, sp, link, arg0 (.source a) rfl, arg1 (.source b) rfl, arg2 (.target dst) rfl⟩
    exact Sub.pair c d dst a b legal left right ctxL ctxR even readyL.first (readyL.second b rfl)
      readyR.first (readyR.second b rfl) same
  | negate a =>
    have apart : a.apart dst = true := ((Bool.and_eq_true _ _).mp legal).1
    obtain ⟨rs, bs⟩ := Neg.execute c dst a left ctxL even apart readyL.first
    obtain ⟨rt, bt⟩ := Neg.execute d dst a right ctxR even apart readyR.first
    have same : BlsFp6NegStandard.RISCV64.SamePublic s t :=
      ⟨pc, sp, link, arg1 (.target dst) rfl, arg0 (.source a) rfl⟩
    have shared := BlsFp6NegStandard.RISCV64.public_trace bs bt same
    exact ⟨_, _, _, (neg_count s).le, rs, shared.symm ▸ rt⟩
  | rotate a =>
    have apart : a.apart dst = true := ((Bool.and_eq_true _ _).mp legal).1
    obtain ⟨rs, is, ps, obsS⟩ := Rotate.execution c dst a apart left ctxL even readyL.first
    obtain ⟨rt, it, pt, obsT⟩ := Rotate.execution d dst a apart right ctxR even readyR.first
    have same : BlsFp6MulVStandard.RISCV64.SamePublic s t :=
      ⟨pc, sp, arg0 (.source a) rfl, arg1 (.target dst) rfl, link⟩
    have shared := BlsFp6MulVStandard.RISCV64.public_trace is it ps pt same obsS obsT
    exact ⟨_, _, _, (BlsFp6MulVStandard.RISCV64.trace_cost s).le, rs, shared.symm ▸ rt⟩
  | inverse a =>
    have exactSite : (⟨dst, Operation.inverse a⟩ : Site) = inverseSite := beq_iff_eq.mp legal
    have dest : dst = .scratch 1 := congrArg Site.destination exactSite
    have op : a = .scratch 0 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst dst a
    exact inverse_pair c d left right ctxL ctxR even readyL.first readyR.first samePC sameLayout

end Crypto.BlsFp12Inverse.RISCV64
