import Proofs.BlsFp12CyclotomicSquareStandard.RISCVPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule c.ambient.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess c.ambient (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, c.ambient.protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : Invocation base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule c.cpu.pc 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  regs : Kept c.cpu out
  frame : ∀ p, c.ambient.protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem output_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement c.ambient.protected s t) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have part (i : Fin 11) (writes : (Operand.work i).group = .result) :
      read (layout c.cpu) s.mem (.work i) = read (layout c.cpu) t.mem (.work i) := by
    apply read_agree (valid_layout c)
    intro p hit
    apply same.memory p ∘ c.ambientIncludes p ∘ Or.inr ∘ Or.inl
    have owns := Operand.inside (valid_layout c) (.work i) hit
    simpa only [outputArea, writes] using owns
  rw [output_tuple, output_tuple, part 5 (by decide), part 6 (by decide), part 7 (by decide),
    part 8 (by decide), part 9 (by decide), part 10 (by decide)]

theorem realize {base : Addr} (c : Invocation base) (env : c.Environment)
    {out : CPU} {events : List (List Access)} (path : Native c c.cpu events out) (result : SerialResult c out) :
    ∃ actual, SailExecution env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess c.ambient a := by
  obtain ⟨final, actual, execution, physical, system, agrees⟩ :=
    path.scheduled env.schedule env.ram 0 env.board env.initial (BorrowAgreement.refl _ _)
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg, agrees.registers]
  refine ⟨actual, ⟨final, execution, physical, system⟩, ⟨(output_agreement c agrees).symm.trans result.value,
    (reg _).trans result.status, agrees.pc.symm.trans result.returns, (reg _).trans result.stack,
    (reg _).trans result.link, fun r kept => (reg r).trans (result.regs r kept),
    fun p held stack output => (agrees.memory p held).symm.trans (result.frame p stack output)⟩, ?_⟩
  intro e hit a present
  obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
  exact path.borrowed e hit original member

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ClosedInvocation
  Environment := fun {_} c => c.toInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {_} c => c.ambient
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := fun {_} c => Result c.toInvocation
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_fp12_cyclotomic_square

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, bound, path, _, facts, _⟩ := paired c.toInvocation c.toInvocation ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, result, permitted⟩ := realize c.toInvocation env path facts
    exact ⟨out, events, scheduled, bound, result, permitted⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, head, tail, valueC, valueD⟩ := paired c.toInvocation d.toInvocation same
    obtain ⟨outC, runC, _, _⟩ := realize c.toInvocation envC head valueC
    obtain ⟨outD, runD, _, _⟩ := realize d.toInvocation envD tail valueD
    exact ⟨outC, outD, events, events.length, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp12_cyclotomic_square
end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
