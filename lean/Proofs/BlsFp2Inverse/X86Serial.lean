import Proofs.BlsFp2Inverse.X86Body
import Proofs.BlsFp2Inverse.ARMSerial

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFp2Square.X86_64 (readCoefficients)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_length)
open EthLib.Base.ByteOrder (ofLE)

def inputValue (s : Cpu) := (readCoefficients s.mem (layout s).input).bytes
def outputValue (s out : Cpu) := (readCoefficients out.mem (layout s).output).values

def instructionBound (fast : Bool) : Nat := enter.length + bodyBound fast + leave.length

structure SerialResult {base : Val} (c : Invocation fast base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  code : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea (layout c.cpu)).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

theorem initial_values {base : Val} (c : Invocation fast base) :
    let saved := execute enter c.cpu
    valueAt (layout c.cpu) (byteView saved.mem) (.input 0) = ofLE (inputValue c.cpu).c0 ∧
    valueAt (layout c.cpu) (byteView saved.mem) (.input 48) = ofLE (inputValue c.cpu).c1 := by
  have entered := enter_effect c.cpu c.live
  have tracked (n : Nat) (known : (Slot.input n).tracked) :
      valueAt (layout c.cpu) (byteView (execute enter c.cpu).mem) (.input n) =
        Crypto.BlsFp2Mul.fieldValue (byteView c.cpu.mem) ((Slot.input n).area (layout c.cpu)).base := by
    rw [valueAt, if_pos known, entered.memory]
    unfold Crypto.BlsFp2Mul.fieldValue
    rw [← limbs_view, ← limbs_view, load_initial c (.input n) known c.inputStack]
  constructor
  · rw [tracked 0 (by decide)]
    change Crypto.BlsFp2Mul.fieldValue (byteView c.cpu.mem) ((layout c.cpu).input + 0#64) = _
    rw [BitVec.add_zero]
    exact (ofLE_words _).symm
  · rw [tracked 48 (by decide)]
    exact (ofLE_words _).symm

theorem start_ready {base : Val} (c : Invocation fast base) {events : List Event}
    (run : LinkedReplay (family fast base) c.authority c.cpu events (execute enter c.cpu)) :
    Ready c .squareReal (execute enter c.cpu) := by
  have start := enter_effect c.cpu c.live
  exact ⟨⟨start.stack, start.input, start.output⟩, start.live, keep_context (initial_context c) run,
    by rw [start.pc, c.pc]; rfl⟩

theorem start_replay {base : Val} (c : Invocation fast base) :
    LinkedReplay (family fast base) c.authority c.cpu (observations enter c.cpu) (execute enter c.cpu) := by
  obtain ⟨events, interpreted, run⟩ := wrapper_fragment enter_fragment (by simpa using c.pc)
    (c.loadedCode .wrapper) (c.codeRights .wrapper) (prepare_grants c) (enter_effect c.cpu c.live).live
  rwa [fragment_observed interpreted enter_scalar] at run

theorem end_replay {base : Val} {c : Invocation fast base} {start s : Cpu} (body : BodyResult c start s) :
    LinkedReplay (family fast base) c.authority s (observations leave s) (execute leave s) := by
  have l : (cleared s).ms = none := body.live
  have sp : (cleared s).regs.get .rsp = (layout c.cpu).temporary := by
    simpa (config := {decide := true}) only [cleared, Regs.get_set_ne] using body.pointers.work
  have grants : Crypto.Poly1305.X86_64.DataGrants c.authority leave s := by
    change (∃ data, Crypto.Poly1305.X86_64.localAccesses s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ =
        some data ∧ ∀ a ∈ data, ∀ p, Crypto.X86_64.DataByte a p →
        canonical p = true ∧ (if a.write then c.authority.writable p else c.authority.readable p)) ∧ _
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    change Crypto.Poly1305.X86_64.DataGrants c.authority _ (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s)
    rw [clear_effect s body.live]
    exact leave_grants c l sp
  obtain ⟨events, interpreted, run⟩ := wrapper_fragment leave_fragment body.pc
    (body.context.loaded .wrapper) (c.codeRights .wrapper) grants
    (return_run body.pointers body.live body.words).live
  rwa [fragment_observed interpreted leave_scalar] at run

theorem result_reference {base : Val} (c : Invocation fast base) {s : Cpu}
    (body : BodyResult c (execute enter c.cpu) s) :
    outputValue c.cpu s = reference (inputValue c.cpu) := by
  have origin := initial_values c
  have canonical : ofLE (inputValue c.cpu).c0 < modulus ∧ ofLE (inputValue c.cpu).c1 < modulus := by
    unfold inputValue
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]
    exact c.canonical
  have result := ARM64.memory_reference (valid_layout c) (slot_nested_apart c) body.memory
    (inputValue c.cpu) origin.1 origin.2 canonical.1 canonical.2
  change (Crypto.BlsFp2Mul.fieldValue (byteView s.mem) ((layout c.cpu).output + 0#64),
    Crypto.BlsFp2Mul.fieldValue (byteView s.mem) ((layout c.cpu).output + 48#64)) = _ at result
  rw [BitVec.add_zero] at result
  exact result

theorem serial_result {base : Val} (c : Invocation fast base) {s : Cpu} {events : List Event}
    (body : BodyResult c (execute enter c.cpu) s)
    (native : LinkedReplay (family fast base) c.authority c.cpu events (execute leave s)) :
    SerialResult c (execute leave s) := by
  have result := return_run body.pointers body.live body.words
  have agrees : outputValue c.cpu (execute leave s) = outputValue c.cpu s := by
    simp only [outputValue, result.memory]
  refine ⟨agrees.trans (result_reference c body), result.result, result.link, result.rsp, result.saved,
    native.keeps_platform, ?_, result.live⟩
  intro p offStack offDestination
  exact native.keeps_unwritable p (fun writable => (c.permissions.write p writable).elim offDestination offStack)

end Crypto.BlsFp2Inverse.X86_64
