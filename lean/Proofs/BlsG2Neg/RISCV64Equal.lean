import Proofs.BlsG2Neg.RISCV64Public
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access memoryEvent CPU Reg)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.BlsG1Neg.RISCV64 (savedReg)

private theorem child_bound (c : Crypto.RISCV64.CPU) :
    (Crypto.BlsFp2NegStandard.RISCV64.observation c).length = 175 := by
  simp only [Crypto.BlsFp2NegStandard.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem Executed.bound {base : Addr} {c : Invocation base} {early mid late : List (List Access)}
    (run : Executed c early mid late) : (early ++ mid ++ late).length ≤ 359 := by
  simp only [List.length_append, run.setup.event_count, run.childEvents, child_bound, run.suffix.event_count]
  decide +kernel

structure AmbientResult {base : Addr} (c : AmbientInvocation base) (out : CPU) : Prop where
  value : Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu))
  statusCode : out.reg 10#5 = 0#64
  fixed : ∀ reg ∈ ([3#5, 4#5] : List Reg), out.reg reg = c.cpu.reg reg
  ethlib : EthLibResult (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu))
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  outside : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p


set_option maxRecDepth 16384 in
theorem run_call {base : Addr} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out early middle late, Executed (clipped c) early middle late ∧
      let events := early ++ middle ++ late
      AmbientSchedule c env events out ∧ events.length ≤ 359 ∧ AmbientResult c out.1 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  let d := clipped c
  have r := ready_call d
  have finished := callee_returned d r
  obtain ⟨early, middle, late, native⟩ := native_path d r finished
  obtain ⟨out, sail, agreement, outside⟩ := native.ambient_scheduled r env
  have result := transport_result agreement (native_result d r finished)
  refine ⟨out, early, middle, late, native, sail, native.bound, ?_, native.allowed⟩
  refine ⟨?_, result.statusCode, result.fixed, ?_, result.returns, result.stack, result.saved, outside⟩
  · simpa only [d, clipped, source, destination, view_mem, view_register, pointAt_restricted] using result.value
  · simpa only [d, clipped, source, destination, view_mem, view_register, pointAt_restricted] using result.ethlib

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => AmbientResult c out.1
  stepBound := fun _ => 359
  scheduled := AmbientSchedule
  costed := fun c env profile seen out cost => AmbientSchedule c env seen out ∧ cost = (seen.map profile).sum
  samePublic a b := source a.cpu = source b.cpu ∧ destination a.cpu = destination b.cpu ∧
    a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

namespace bls_g2_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, e, m, late, _, ran, bound, result, allowed⟩ := run_call call env
    refine ⟨out, e ++ m ++ late, ran, bound, result, ?_⟩
    intro event he access ha
    obtain ⟨native, hn, rfl⟩ := List.mem_map.mp ha
    exact allowed event he native hn
  · intro base lhs rhs envA envB same profile
    obtain ⟨outA, eA, mA, lateA, left, runA, _, _, _⟩ := run_call lhs envA
    obtain ⟨outB, eB, mB, lateB, right, runB, _, _, _⟩ := run_call rhs envB
    have trace := same_trace left right same
    rw [← trace] at runB
    exact ⟨outA, outB, eA ++ mA ++ lateA, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_g2_neg
end Crypto.BlsG2Neg.RISCV64
