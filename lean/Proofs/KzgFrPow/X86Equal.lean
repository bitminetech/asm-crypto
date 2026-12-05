import Proofs.KzgFrPow.X86Public
import Reference.KzgFrPow
import Proofs.KzgFrInverse.X86Platform
import Proofs.KzgFrPow.X86TraceBound

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse.X86_64
open Crypto.Kzg.FrInverse (decode encode)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.X86_64 (Event ReportedAccess byteView savedReg platformState)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)

def Invocation.Environment {base : Val} (c : Invocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu)

def inputBytes (s : Cpu) : ScalarBytes := toLE 32 (readLimbs s.mem (inputArea s).base).value
def exponentBytes (s : Cpu) : ScalarBytes := toLE 32 (exponentAt s).value
def outputBytes (entry out : Cpu) : ScalarBytes := toLE 32 (readLimbs out.mem (outputArea entry).base).value

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : outputBytes c.cpu out = referenceBytes (inputBytes c.cpu) (exponentBytes c.cpu)
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem serial_live {base : Val} (c : Invocation base) : (serial c.cpu).ms = none := by
  have facts := execute_return (outputCopied c.cpu) 72#64 c.output_regs.2.2 (c.return_link.symm ▸ c.returnTarget)
  exact facts.2.2.2.1

private theorem decode_input {base : Val} (c : Invocation base) : decode (inputBytes c.cpu) = originalFr c.cpu := by
  rw [decode, inputBytes, ofLE_toLE]
  have fits : (readLimbs c.cpu.mem (inputArea c.cpu).base).value < 256 ^ 32 :=
    (readLimbs c.cpu.mem (inputArea c.cpu).base).value_lt
  rw [Nat.mod_eq_of_lt fits]
  rfl

attribute [local irreducible] serial

private theorem scheduled_output {base : Val} (c : Invocation base) (s : Cpu) (m : Mem)
    (agreed : KeepsBorrowed (scope base c.cpu) s.mem.read m.read)
    (value : (readLimbs s.mem (outputArea c.cpu).base).value = answer c.cpu) :
    toLE 32 (readLimbs m (outputArea c.cpu).base).value = referenceBytes (inputBytes c.cpu) (exponentBytes c.cpu) := by
  have contents : readLimbs m (outputArea c.cpu).base = readLimbs s.mem (outputArea c.cpu).base := by
    apply block_agrees _ c.outputExtent (by change 32 ≤ 32; decide)
    intro p h
    exact same_cell_of_read (agreed p (.inr (.inr h)))
  have fit : (exponentAt c.cpu).value < 256 ^ 32 := limbs_fit (readLimbs c.cpu.mem (exponentArea c.cpu).base)
  rw [contents, value, answer, referenceBytes, decode_input c, exponentValue, exponentBytes, ofLE_toLE, Nat.mod_eq_of_lt fit]
  rfl

private theorem scheduled_frame {base : Val} (c : Invocation base) (s : Cpu) (m : Mem)
    (agreed : KeepsBorrowed (scope base c.cpu) s.mem.read m.read)
    (frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
      (byteView s.mem).cells p = (byteView c.cpu.mem).cells p) :
    ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → m.read p = c.cpu.mem.read p := by
  intro p held away
  have same := frame p (fun h => away (.inl h)) (fun h => away (.inr h))
  exact (agreed p held).trans (read8_of_cell p same)

private theorem replace_memory_result {base : Val} (c : Invocation base) (s : Cpu) (m : Mem)
    (facts : SerialResult c s) (live : s.ms = none) (platform : platformState s = platformState c.cpu)
    (agreed : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    Result c {s with mem := m} :=
  ⟨scheduled_output c s m agreed facts.result, facts.pc, facts.stack, live, facts.preserved, platform,
    scheduled_frame c s m agreed facts.frame⟩

private theorem result_of_schedule {base : Val} (c : Invocation base) (m : Mem)
    (agreed : KeepsBorrowed (scope base c.cpu) (serial c.cpu).mem.read m.read) :
    Result c {(serial c.cpu) with mem := m} :=
  replace_memory_result c (serial c.cpu) m c.serial_facts (serial_live c) c.serial_trace.keeps_platform agreed

theorem Invocation.schedule {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule base c.authority env 0 c.cpu (serialEvents c.cpu) out ∧ Result c out ∧
      ∀ e ∈ serialEvents c.cpu, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have run := c.serial_trace
  obtain ⟨m, actual, held⟩ := run.scheduled env c.permissions c.wrapper_held c.multiply_held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have entry : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [entry] at actual
  exact ⟨_, actual, result_of_schedule c m held, run.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace kzg_fr_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, path, result, ownership⟩ := c.schedule env
    exact ⟨out, _, path, serial_bound c.cpu, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ ownership e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := a.schedule envA
    obtain ⟨outB, runB, _, _⟩ := b.schedule envB
    rw [← trace_public same] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_pow
end Crypto.Kzg.FrPow.X86_64
