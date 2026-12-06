import Proofs.BlsFp2Inverse.RISCVSerial
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (BorrowedNative)

structure ClosedInvocation.Environment {base : Addr} (c : ClosedInvocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} {c : ClosedInvocation base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule base 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : ClosedInvocation base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  link : out.reg 1#5 = c.cpu.reg 1#5
  kept : Kept c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea (layout c.cpu)).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem output_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s t) :
    outputValue c.cpu s = outputValue c.cpu t := by
  have retained (offset : Nat) (slot : (Slot.output offset).tracked) :
      readLimbs s.mem ((layout c.cpu).output + BitVec.ofNat 64 offset) =
      readLimbs t.mem ((layout c.cpu).output + BitVec.ofNat 64 offset) := by
    have stays : ReadSame s.mem t.mem ((Slot.output offset).area (layout c.cpu)) :=
      fun p h => same.memory p (.inr (.inl (slot_inside (valid_layout c) _ slot p h)))
    exact stays.limbs (slot_valid (valid_layout c) _ slot) (by change 48 ≤ 48; decide)
  have lo := retained 0 (by decide)
  have hi := retained 48 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at lo
  unfold outputValue coefficients Crypto.BlsFp2Add.Coefficients.values
  rw [lo, hi]

theorem realize {base : Addr} (c : ClosedInvocation base) (env : c.Environment) {out : CPU} {events : List (List Access)}
    (path : Native c.toInvocation c.cpu events out) (result : SerialResult c.toInvocation out) :
    ∃ actual, SailExecution env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  have scheduled := path.scheduled
  change ∀ (env : MemorySchedule c.ambient.protected), _ at scheduled
  rw [c.exactScope] at scheduled
  obtain ⟨final, actual, execution, physical, system, agrees⟩ :=
    scheduled env.schedule env.ram 0 env.board env.initial (BorrowAgreement.refl _ _)
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg, agrees.registers]
  refine ⟨actual, ⟨final, execution, physical, system⟩, ⟨(output_agreement c.toInvocation agrees).symm.trans result.value,
    (reg _).trans result.code, agrees.pc.symm.trans result.returns, (reg _).trans result.stack,
    (reg _).trans result.link, fun r present => (reg r).trans (result.kept r present),
    fun p held frame output => (agrees.memory p held).symm.trans (result.frame p frame output)⟩, ?_⟩
  intro e hit a present
  obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
  rw [← c.exactScope]
  exact path.borrowed e hit original member

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ClosedInvocation
  Environment := ClosedInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_fp2_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, bound, path, _, facts, _⟩ := paired c.toInvocation c.toInvocation ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, result, permitted⟩ := realize c env path facts
    exact ⟨out, events, scheduled, bound, result, permitted⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, nativeC, nativeD, valueC, valueD⟩ := paired c.toInvocation d.toInvocation same
    obtain ⟨outC, runC, _, _⟩ := realize c envC nativeC valueC
    obtain ⟨outD, runD, _, _⟩ := realize d envD nativeD valueD
    exact ⟨outC, outD, events, events.length, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_fp2_inverse
end Crypto.BlsFp2Inverse.RISCV64
