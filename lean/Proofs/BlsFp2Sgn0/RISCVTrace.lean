import Proofs.BlsFp2Sgn0.RISCVPath
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations)
open Crypto.BlsFpCanonical.RISCV64 (frameBase)

private abbrev runCore := Crypto.Poly1305.RISCV64.execute

def SamePublic {base : Addr} (a b : Invocation base) : Prop :=
  a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

private theorem first_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    observations firstTransfer a.cpu = observations firstTransfer b.cpu := by
  have known : (publicPath firstTransfer [0#5, 1#5, 2#5, 10#5, 11#5]).isSome = true := by decide +kernel
  obtain ⟨_, trace⟩ := Option.isSome_iff_exists.mp known
  apply (public_path trace ⟨a.pc.trans b.pc.symm, ?_⟩).1
  intro r used
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero a.cpu).trans (Crypto.RISCV64.reg_zero b.cpu).symm
  · exact same.2.2.2
  · exact same.1
  · exact same.2.1
  · exact same.2.2.1

private theorem child_public {base : Addr} {a b : Invocation base} {s t : CPU} (same : SamePublic a b)
    {upper : Bool} (g : ChildPoint a upper s) (h : ChildPoint b upper t) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.SamePublic g.invocation h.invocation := by
  change s.reg 2#5 = t.reg 2#5 ∧ (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion s).base =
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion t).base ∧ (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion s).base =
      (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion t).base ∧ s.reg 1#5 = t.reg 1#5
  have source : (coefficient a.cpu upper).base = (coefficient b.cpu upper).base := by
    simp only [coefficient, Crypto.HMACSHA256.regionSlice, same.2.1]
  rw [g.sp, h.sp, frameBase, frameBase, same.1, g.input_region, h.input_region, source, g.output_region, h.output_region,
    scratch_location, scratch_location, same.1, g.link, h.link]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem middle_trace {base : Addr} {a b : Invocation base} {s t : CPU} (same : SamePublic a b)
    (g : AfterFirst a s) (h : AfterFirst b t) :
    betweenEvents s = betweenEvents t := by
  have clocks : s.pc = t.pc := g.pc.trans h.pc.symm
  have stack : s.reg 2#5 = t.reg 2#5 := by rw [g.stack, h.stack, frameBase, frameBase, same.1]
  have known : (publicPath lowScan [0#5, 2#5]).isSome = true := by decide +kernel
  obtain ⟨_, trace⟩ := Option.isSome_iff_exists.mp known
  have introFlow : PublicFlow [0#5, 2#5] s t := by
    refine ⟨clocks, ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact stack
  have entryTrace := (public_path trace introFlow).1
  have scan := low_effect s
  have scanOther := low_effect t
  have folds : (publicPath (loopCode 6) [0#5, 7#5, 29#5]).isSome = true := by decide +kernel
  obtain ⟨_, folded⟩ := Option.isSome_iff_exists.mp folds
  have foldFlow : PublicFlow [0#5, 7#5, 29#5] (lowReady s) (lowReady t) := by
    refine ⟨by rw [scan.pc, scanOther.pc, clocks], ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact scan.count.trans scanOther.count.symm
    · exact scan.cursor.trans (stack.trans scanOther.cursor.symm)
  have loops := (public_path folded foldFlow).1
  have flagPC := (scanned_pc g).trans (scanned_pc h).symm
  have flag : flagEvents (scanned s) = flagEvents (scanned t) := by simp only [flagEvents, flagPC]
  have branch : (publicPath secondTransfer []).isSome = true := by decide +kernel
  obtain ⟨_, taken⟩ := Option.isSome_iff_exists.mp branch
  have nextPC : (flagOp.step (scanned s)).pc = (flagOp.step (scanned t)).pc := congrArg (· + 4#64) flagPC
  have call := (public_path taken ⟨nextPC, by simp⟩).1
  rw [betweenEvents, betweenEvents, entryTrace, loops, flag, call]

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (runCore a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons head rest ih => simp only [observations, List.cons_append, ih, runCore, Crypto.Poly1305.RISCV64.execute, List.foldl_cons]

private theorem tail_trace {base : Addr} {a b : Invocation base} {s t : CPU} (same : SamePublic a b)
    (g : BeforeEmit a s) (h : BeforeEmit b t) : observations exitCode s = observations exitCode t := by
  let body := exitCode.dropLast
  let returnOp := Crypto.X25519.Add.RISCV64.scalar .ret 2
  have split : exitCode = body ++ [returnOp] := by decide +kernel
  have checked : (publicPath body [0#5, 2#5, 9#5]).isSome = true := by decide +kernel
  obtain ⟨_, trace⟩ := Option.isSome_iff_exists.mp checked
  have flow : PublicFlow [0#5, 2#5, 9#5] s t := by
    refine ⟨g.pc.trans h.pc.symm, ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · rw [g.stack, h.stack, frameBase, frameBase, same.1]
    · exact g.output.trans (same.2.2.1.trans h.output.symm)
  have final := public_path trace flow
  rw [split, observations_append, observations_append, final.1]
  have event (u : CPU) : observations [returnOp] u = [[.fetch u.pc 2]] := rfl
  rw [event, event, final.2.pc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem public_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t u v : CPU} {l₁ l₂ r₁ r₂ : List (List Access)}
    (left : Path a s t l₁ l₂) (right : Path b u v r₁ r₂) :
    events a s t l₁ l₂ = events b u v r₁ r₂ := by
  have lo := left.firstTrace.same_public (child_public same left.first right.first) right.firstTrace
  have hi := left.secondTrace.same_public (child_public same left.second right.second) right.secondTrace
  rw [events, events, first_trace same, lo, middle_trace same left.afterFirst right.afterFirst, hi,
    tail_trace same left.beforeEmit right.beforeEmit]

end Crypto.BlsFp2Sgn0.RISCV64
