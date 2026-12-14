import Proofs.BlsFp12CyclotomicPow.RISCVClip
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp12Mul (element values fp6_bytes_agree coefficientAt coefficient_valid coefficient_inside)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (parameters c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (parameters c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : Placement c.cpu (parameters c.cpu)

def Execution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  (∃ actual, SailPath c.cpu env.schedule 0 env.machine c.cpu events actual out ∧
    StateAgrees actual out ∧ SystemRegistersAgree env.machine actual) ∧
    ∃ serial, Path c.cpu c.cpu events serial ∧
      ∀ p, ¬(parameters c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : values out.mem (resultRegion c.cpu).base =
    reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (parameters c.cpu).protected p → ¬(stack c.cpu).Contains p → ¬(resultRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Addr} (c : Call base) {state out : CPU} {events : List (List Access)}
    (path : Path c.cpu c.cpu events state) (agree : BorrowAgreement (parameters c.cpu).protected state out)
    {small : CPU} (native : NativeResult (clipped c) small)
    (seen : small = BlsFp6Mul.RISCV64.view (parameters c.cpu) state)
    (frame : ∀ p, ¬(parameters c.cpu).exclusive p → state.mem.cells p = c.cpu.mem.cells p) : Result c out := by
  have regs (r : Reg) : out.reg r = state.reg r := by simp only [CPU.reg, agree.registers]
  let p := (resultRegion c.cpu).base
  have words (i : Fin 2) : readFp6 out.mem (coefficientAt p i) = readFp6 state.mem (coefficientAt p i) :=
    fp6_bytes_agree _ _ (coefficient_valid c.resultValid i)
      (fun a h => (agree.memory a (.inr (.inl (coefficient_inside c.resultValid i a h)))).symm)
  have low : readFp6 out.mem p = readFp6 state.mem p := by simpa [coefficientAt] using words 0
  have high : readFp6 out.mem (p + 288#64) = readFp6 state.mem (p + 288#64) := words 1
  have resultValue : values out.mem p = values state.mem p := by unfold values; rw [low, high]
  have value := native.value
  rw [seen] at value
  change values (BlsFp6Mul.RISCV64.view (parameters c.cpu) state).mem (resultRegion c.cpu).base =
    reference (element (BlsFp6Mul.RISCV64.view (parameters c.cpu) c.cpu).mem (baseRegion c.cpu).base)
      (exponent (BlsFp6Mul.RISCV64.view (parameters c.cpu) c.cpu)) at value
  rw [element_view,exponent_view] at value
  have raw : values state.mem p = reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu) := by
    simpa only [values,readFp6,BlsFp6Neg.readFp2,BlsFpNeg.ARM64.readWords,BlsFp6Mul.RISCV64.view_mem,
      BlsFp6Mul.RISCV64.restricted_read64] using value
  subst small
  exact ⟨resultValue.trans raw, (regs _).trans native.status, agree.pc.symm.trans native.pc,
    (regs _).trans native.sp, fun i => (regs _).trans (native.saved i),
    ⟨(regs _).trans (path.platform _ (.inl rfl)), (regs _).trans (path.platform _ (.inr rfl))⟩,
    fun p grant ws wo => (agree.memory p grant).symm.trans (frame p (fun h => h.elim wo ws))⟩


private theorem complete_call {base : Addr} (c : Call base) (env : c.Environment)
    {out : CPU} {events : List (List Access)}
    (path : Path (clipped c).cpu (clipped c).cpu events out) (native : NativeResult (clipped c) out) :
    ∃ actual, Execution c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters c.cpu) (memoryEvent a) := by
  have rights := path.borrowed_accesses (clipped c).permissions
  change ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters (BlsFp6Mul.RISCV64.view (parameters c.cpu) c.cpu)) (memoryEvent a) at rights
  rw [parameters_view] at rights
  obtain ⟨serial,run,seen,frame⟩ := restore (start := (clipped c).cpu) env.placement rfl path (raw := c.cpu) rfl
  obtain ⟨machine, actual, sail, state, platform, agree⟩ :=
    run.sail env.placement env.schedule 0 (BorrowAgreement.refl _ _) rights env.board env.initial
  exact ⟨actual, ⟨⟨machine,sail,state,platform⟩,serial,run,frame⟩,transport c run agree native seen frame,rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => traceBound
  scheduled := fun {_base} c env events out => Execution c env events out
  costed := fun {_base} c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨_, _, events, path, _, native, _, count⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, executed, result, rights⟩ := complete_call c env path native
  refine ⟨out, events, executed, count, result, ?_⟩
  intro e member access seen
  obtain ⟨a, step, rfl⟩ := List.mem_map.mp seen
  exact rights e member a step

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  have pub : SamePublic (clipped a).cpu (clipped b).cpu := by
    refine ⟨same.pc,same.stack,same.link,same.result,same.operand,same.exponentPtr,?_⟩
    exact (exponent_view _ _).trans (same.exponentValue.trans (exponent_view _ _).symm)
  obtain ⟨_, _, events, pa, pb, ra, rb, _⟩ := paired (clipped a) (clipped b) pub
  obtain ⟨outA, sa, _, _⟩ := complete_call a envA pa ra
  obtain ⟨outB, sb, _, _⟩ := complete_call b envB pb rb
  exact ⟨outA, outB, events, events.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_fp12_cyclotomic_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp12_cyclotomic_pow
end Crypto.BlsFp12CyclotomicPow.RISCV64.Ambient
