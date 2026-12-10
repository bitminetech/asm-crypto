import Proofs.BlsFpPow.X86StandardStatus
import Proofs.BlsFpPow.X86Functional

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.BlsFpNeg (FieldElement Words)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpPow.X86_64 (scaleIndex)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

theorem WrapperReplay.platform {accelerated : Bool} {base : Val} {a : Authority} {s t : Cpu} {trace : List Event}
    (path : WrapperReplay accelerated base a s trace t) : platformState t = platformState s := by
  induction path with
  | nil => rfl
  | @step s out op events data live _ form _ _ _ ih =>
    apply ih.trans
    cases form with
    | ordinary allowed => exact Crypto.X25519.Invert.X86_64.linked_platform allowed s live
    | scale exactOp =>
      subst op
      have direction (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
          (Flags.shiftFlags .shl .q x y count cf overflow af f).df = f.df := rfl
      simp (config := {decide := true}) [platformState, scaleIndex, X86.step, Cpu.stopped, live, Op.lockIllegal,
        Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Value.trunc_q, Value.writeView_q, direction]

theorem Native.platform {accelerated : Bool} {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (path : Native accelerated base a s events t) : platformState t = platformState s := by
  induction path with
  | done => rfl
  | wrapper first _ ih => exact ih.trans first.platform
  | baseline first _ ih => exact ih.trans first.platform
  | accelerated first _ ih => exact ih.trans first.platform

def bytes (w : Words) : FieldElement := toLE 48 w.value
def inputBytes (s : Cpu) : FieldElement := bytes (readLimbs s.mem (baseArea s).base)
def exponentBytes {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : FieldElement := bytes c.exponentWords
def resultBytes (s out : Cpu) : FieldElement := bytes (readLimbs out.mem (outputArea s).base)

private theorem decode_bytes (w : Words) : ofLE (bytes w) = w.value := by
  rw [bytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

structure Result {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (out : Cpu) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c)
  status : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saves : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope accelerated base c.cpu).protected p → ¬(scope accelerated base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

theorem result_reference {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (out : Cpu)
    (power : (readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value) :
    resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c) := by
  unfold resultBytes bytes
  rw [power]
  unfold reference inputBytes exponentBytes exponentValue
  rw [decode_bytes, decode_bytes]
  rfl


namespace StandardCall
set_option maxRecDepth 16000 in
theorem serial {base : Val} (c : Invocation false base) :
    ∃ out events, Native false base c.authority c.cpu events out ∧ Result c out := by
  obtain ⟨timeToWrite, _, path, evaluated⟩ := evaluate c
  obtain ⟨timeToReturn, _, copied, pc, live, stack, value, link, saved⟩ :=
    copy_output c evaluated.frame evaluated.value evaluated.pc (path.keeps_code c.wrapperRights c.image)
  have before := path.append (Native.ofWrapper copied)
  obtain ⟨returned, final, status⟩ := finish_status_exact c pc stack live (before.keeps_code c.wrapperRights c.image) link saved
  let out := execute (returnCode 824#64 7) (cleared timeToReturn)
  have complete := before.append (Native.ofWrapper returned)
  have bytes : (readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value := by
    rw [final.memory]
    exact value
  refine ⟨out, _, complete, ⟨result_reference c out bytes, status, final.pc, final.stack, final.live, final.saved,
    complete.platform, ?_⟩⟩
  intro p _ outside
  exact complete.keeps_unwritable p (fun h => outside (c.permissions.write p h))
end StandardCall

namespace ADX
set_option maxRecDepth 16000 in
theorem serial {base : Val} (c : Invocation true base) :
    ∃ out events, Native true base c.authority c.cpu events out ∧ Result c out := by
  obtain ⟨timeToWrite, _, path, evaluated⟩ := evaluate c
  obtain ⟨timeToReturn, _, copied, pc, live, stack, value, link, saved⟩ :=
    copy_output c evaluated.frame evaluated.value evaluated.pc (path.keeps_code c.wrapperRights c.image)
  have before := path.append (Native.ofWrapper copied)
  obtain ⟨returned, final, status⟩ := finish_status_exact c pc stack live (before.keeps_code c.wrapperRights c.image) link saved
  let out := execute (returnCode 824#64 7) (cleared timeToReturn)
  have complete := before.append (Native.ofWrapper returned)
  have bytes : (readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value := by
    rw [final.memory]
    exact value
  refine ⟨out, _, complete, ⟨result_reference c out bytes, status, final.pc, final.stack, final.live, final.saved,
    complete.platform, ?_⟩⟩
  intro p _ outside
  exact complete.keeps_unwritable p (fun h => outside (c.permissions.write p h))
end ADX

end Crypto.BlsFpPow.X86_64.Standard
