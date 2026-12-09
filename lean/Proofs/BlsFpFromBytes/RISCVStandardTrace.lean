import Proofs.BlsFpFromBytes.RISCVStandardTraceCore
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64 (frameBase restoreLoads saved epilogue)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)

attribute [local irreducible] execute decided comparedState called multiplied

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem tail_trace (s t : CPU) (code : Addr) (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations (tail code) s = observations (tail code) t := by
  let instruction := scalar (.addi 10 0 code) 2
  change instruction.accesses s :: observations epilogue (instruction.step s) =
    instruction.accesses t :: observations epilogue (instruction.step t)
  change [Access.fetch s.pc 2] :: _ = [Access.fetch t.pc 2] :: _
  have q (u : CPU) : instruction.step u = report u code := report_effect u code
  rw [pc, q, q]
  have p : (report s code).pc = (report t code).pc := congrArg (· + 2#64) pc
  have r : (report s code).reg 2#5 = (report t code).reg 2#5 := by
    simpa (config := {decide := true}) [report, CPU.reg, CPU.put] using stack
  rw [epilogue_trace _ _ p r]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem decision_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    observations (beforeTest ++ [test]) a.cpu = observations (beforeTest ++ [test]) b.cpu := by
  rw [observations_append, observations_append, before_effect, before_effect, before_trace same]
  have atTest (s : CPU) : observations [test] s = [[.fetch s.pc 4]] := rfl
  rw [atTest, atTest, compared_pc a, compared_pc b]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem setup_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (hA : a.valid) (hB : b.valid) :
    observations (validSetup ++ [call]) (decided a.cpu) = observations (validSetup ++ [call]) (decided b.cpu) := by
  have checked : (publicPath (validSetup ++ [call]) [2#5]).isSome = true := by decide +kernel
  obtain ⟨last, cert⟩ := Option.isSome_iff_exists.mp checked
  have site : (decided a.cpu).pc = (decided b.cpu).pc := by rw [decision_pc, decision_pc, if_pos hA, if_pos hB]
  have stack : (decided a.cpu).reg 2#5 = (decided b.cpu).reg 2#5 :=
    (decision_stack a.cpu).trans ((congrArg (· - 160#64) same.1).trans (decision_stack b.cpu).symm)
  exact (public_path cert ⟨site, fun r hit => List.mem_singleton.mp hit ▸ stack⟩).1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem public_accept {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (hA : a.valid) (hB : b.valid)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List (List Access)} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ a₁ ++ a₂ = b₀ ++ b₁ ++ b₂ := by
  have one := call_ready a hA
  have two := call_ready b hB
  have outerTrace : observations transfer a.cpu = observations transfer b.cpu := by
    rw [transfer, observations_append (beforeTest ++ [test]) _ a.cpu,
      observations_append (beforeTest ++ [test]) _ b.cpu, decided_effect, decided_effect,
      decision_trace same, setup_trace same hA hB]
  have pre := left.wrapper.observations_eq.trans (outerTrace.trans right.wrapper.observations_eq.symm)
  have mul := left.inner.observations_eq.trans ((mul_trace same one two).trans right.inner.observations_eq.symm)
  obtain ⟨wa, ma⟩ := one.native_mul
  obtain ⟨wb, mb⟩ := two.native_mul
  have cpc := (one.mul_pc wa ma).trans (two.mul_pc wb mb).symm
  have stack : (multiplied a.cpu).reg 2#5 = (multiplied b.cpu).reg 2#5 :=
    ma.stack.trans (one.sp.trans ((congrArg (· - 160#64) same.1).trans (two.sp.symm.trans mb.stack.symm)))
  have post := left.tail.observations_eq.trans ((tail_trace _ _ 0 cpc stack).trans right.tail.observations_eq.symm)
  rw [pre, mul, post]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem public_reject {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (hA : ¬a.valid) (hB : ¬b.valid)
    {first second : List (List Access)}
    (left : Crypto.Poly1305.RISCV64.Replay riscvInstructions base a.cpu rejectProgram first (rejection a.cpu))
    (right : Crypto.Poly1305.RISCV64.Replay riscvInstructions base b.cpu rejectProgram second (rejection b.cpu)) :
    first = second := by
  have pc : (decided a.cpu).pc = (decided b.cpu).pc := by rw [decision_pc, decision_pc, if_neg hA, if_neg hB]
  have stack : (decided a.cpu).reg 2#5 = (decided b.cpu).reg 2#5 :=
    (decision_stack a.cpu).trans ((congrArg (· - 160#64) same.1).trans (decision_stack b.cpu).symm)
  rw [left.observations_eq, right.observations_eq, rejectProgram, observations_append (beforeTest ++ [test]) _ a.cpu,
    observations_append (beforeTest ++ [test]) _ b.cpu,
    decided_effect, decided_effect, decision_trace same, tail_trace _ _ 10 pc stack]

end Crypto.BlsFpFromBytes.StandardRISCV64
