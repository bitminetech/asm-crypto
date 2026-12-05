import Proofs.BlsFpPow.X86Return

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64 (Event Environment ReportedAccess savedReg platformState)
open Crypto.BlsFpNeg (FieldElement Words)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def bytes (w : Words) : FieldElement := toLE 48 w.value
def inputBytes (s : Cpu) : FieldElement := bytes (readLimbs s.mem (baseArea s).base)
def exponentBytes {base : Val} (c : Invocation base) : FieldElement := bytes c.exponentWords
def resultBytes (s out : Cpu) : FieldElement := bytes (readLimbs out.mem (outputArea s).base)

private theorem decode_bytes (w : Words) : ofLE (bytes w) = w.value := by
  rw [bytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c)
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saves : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

theorem result_reference {base : Val} (c : Invocation base) (out : Cpu)
    (power : (readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value) :
    resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c) := by
  unfold resultBytes bytes
  rw [power]
  unfold reference inputBytes exponentBytes exponentValue
  rw [decode_bytes, decode_bytes]
  rfl

set_option maxRecDepth 16000 in
theorem serial {base : Val} (c : Invocation base) :
    ∃ out events, Native base c.authority c.cpu events out ∧ Result c out := by
  obtain ⟨timeToWrite, _, path, evaluated⟩ := evaluate c
  obtain ⟨timeToReturn, _, copied, pc, live, stack, value, link, saved⟩ :=
    copy_output c evaluated (path.keeps_code c.wrapperRights c.image)
  have before := path.append (Native.ofWrapper copied)
  obtain ⟨_, returned, final⟩ := finish_call c pc stack live (before.keeps_code c.wrapperRights c.image) link saved
  let out := execute (returnCode 824#64 7) timeToReturn
  have complete := before.append (Native.ofWrapper returned)
  have bytes : (readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value := by
    rw [final.memory]
    exact value
  refine ⟨out, _, complete, ⟨result_reference c out bytes, final.pc, final.stack, final.live, final.saved,
    complete.platform, ?_⟩⟩
  intro p _ outside
  exact complete.keeps_unwritable p (fun h => outside (c.permissions.write p h))

theorem scheduled_value {base : Val} (c : Invocation base) (env : Environment (scope base c.cpu))
    {out : Cpu} {events : List Event} (path : Native base c.authority c.cpu events out)
    (result : Result c out) :
    ∃ actual, LinkedSchedule base c.authority env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (ReportedAccess event.1 event.2.1 event.2.2) := by
  obtain ⟨mem, execution, held⟩ := path.scheduled env c.permissions c.wrapper_held c.callee_held 0 c.cpu.mem
    (fun _ _ => rfl)
  let actual := {out with mem := mem}
  have outputBytes : Result c actual := by
    have outputSame : ReadSame actual.mem out.mem (outputArea c.cpu) := fun p h => held p (.inr (.inr h))
    have value := read_words_eq outputSame c.outputExtent (by change 48 ≤ 48; decide)
    refine ⟨?_, result.pc, result.stack, result.live, result.saves, result.platform, ?_⟩
    · unfold resultBytes
      rw [value]
      exact result.value
    · intro p inside fixed
      exact (held p inside).trans (result.frame p inside fixed)
  exact ⟨actual, execution, outputBytes, path.borrowed c.permissions⟩

end Crypto.BlsFpPow.X86_64
