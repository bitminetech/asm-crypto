import Proofs.BlsFpPow.RISCVStandardPublicValue
import Proofs.BlsFpPow.RISCVStandardPublicTail
import Proofs.BlsFpPow.RISCVStandardLinkedSail
import Proofs.HMACSHA256.BorrowedNative
import Reference.BlsFpPow

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (FieldElement Words)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def instructionBound : Nat := 500000

set_option maxRecDepth 16000 in
private theorem total_fits :
    (14 * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8) + 1059) + (96 * roundBudget + 45) + 55 ≤ instructionBound := by
  decide +kernel

set_option maxRecDepth 17000 in
theorem paired {base : Addr} {a b : Invocation base} (pub : SamePublic a b) :
    ∃ outS outT events, events.length ≤ instructionBound ∧
      Native base a.cpu events outS ∧ Native base b.cpu events outT ∧ SerialResult a outS ∧ SerialResult b outT := by
  obtain ⟨_, _, s, t, _, setupSize, setupS, setupT, scanS, scanT, tableS, tableT⟩ := table_scan_public pub
  obtain ⟨_, _, _, powerSize, powS, powT, valueS, valueT⟩ := scanned_public pub scanS scanT
    (setupS.keep_images a.images) (setupT.keep_images b.images) tableS tableT
  obtain ⟨outS, outT, events, size, runS, runT, outputS, outputT⟩ :=
    finish_public pub (setupS.append powS) (setupT.append powT) valueS valueT
  refine ⟨outS, outT, events, ?_, runS, runT, outputS, outputT⟩
  rw [size, List.length_append]
  exact (Nat.add_le_add_right (Nat.add_le_add setupSize powerSize) 55).trans total_fits

def encoded (words : Words) : FieldElement := toLE 48 words.value
def inputBytes (s : CPU) : FieldElement := encoded (readLimbs s.mem (inputArea s).base)
def exponentBytes {base : Addr} (c : Invocation base) : FieldElement := encoded c.exponentWords
def resultBytes (s out : CPU) : FieldElement := encoded (readLimbs out.mem (outputArea s).base)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
  output : resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c)
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(fullStack c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem decode_encoded (words : Words) : ofLE (encoded words) = words.value := by
  rw [encoded, ofLE_toLE]
  exact Nat.mod_eq_of_lt words.value_lt

private theorem scheduled_result {base : Addr} (c : Invocation base) {serial out : CPU}
    (result : SerialResult c serial) (same : BorrowAgreement (scope base c.cpu).protected serial out) : Result c out := by
  have read : ReadSame out.mem serial.mem (outputArea c.cpu) := fun p inside => (same.memory p (.inr (.inl inside))).symm
  have words := read.limbs c.output.extent (by change 48 ≤ 48; decide)
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨(regs _).trans result.status, ?_, same.pc.symm.trans result.pc, (regs _).trans result.stack, fun i => (regs _).trans (result.saved i),
    fun r hr => (regs _).trans (result.platform r hr), fun p held offStack offOutput =>
      (same.memory p held).symm.trans (result.frame p offStack offOutput)⟩
  unfold resultBytes encoded
  rw [words, result.output]
  unfold reference inputBytes exponentBytes exponentValue
  rw [decode_encoded, decode_encoded]
  rfl

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

private theorem run_scheduled {base : Addr} (c : Invocation base) (env : c.Environment)
    {serial : CPU} {events : List (List Access)} (run : Native base c.cpu events serial) (result : SerialResult c serial) :
    ∃ out, SailExecution c env events out ∧ Result c out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  have rights := run.borrowed c.permissions
  obtain ⟨out, scheduled, same⟩ := run.schedule env.schedule c.code_held rights 0 c.cpu (BorrowAgreement.refl _ _)
  obtain ⟨final, actual, agrees, stable⟩ := scheduled.to_sail ⟨c.code_held, env.ram⟩ rights env.board env.initial
  refine ⟨out, ⟨final, actual, agrees, stable⟩, scheduled_result c result same, ?_⟩
  intro e he a ha
  obtain ⟨access, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he access member

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := SailExecution
  costed := fun c env profile events out cost => SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, events, count, path, _, result, _⟩ := paired self
    obtain ⟨out, run, value, grants⟩ := run_scheduled c env path result
    exact ⟨out, events, run, count, value, grants⟩
  · intro base a b envA envB same profile
    obtain ⟨_, _, events, _, pathA, pathB, resultA, resultB⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := run_scheduled a envA pathA resultA
    obtain ⟨outB, runB, _, _⟩ := run_scheduled b envB pathB resultB
    exact ⟨outA, outB, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_pow
end Crypto.BlsFpPow.RISCV64.Standard
