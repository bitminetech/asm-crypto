import Proofs.KzgFrPow.X86Body

noncomputable section

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64 (Event byteView)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Neg (copyRegion)
open EthLib.Cryptography.Bls (Fr)

def outputSetup := resultCursors ++ copies
def outputReady (s : Cpu) := execute resultCursors (bodyOutput s)
def outputCopied (s : Cpu) := execute copies (outputReady s)
def outputEvents (s : Cpu) : List Event := publicEvents outputSetup (bodyOutput s)
def throughOutputEvents (s : Cpu) : List Event := (initEvents s ++ bodyEvents s) ++ outputEvents s

theorem output_setup_checked : Wrapper.power.checkFragment 0xe0 outputSetup = true := by decide +kernel

theorem after_copy_checked :
    Wrapper.power.checkFragment 0x11f (Crypto.HMACSHA256.X86_64.returnCode 72#64 4) = true := by decide +kernel

structure OutputReady (s : Cpu) : Prop where
  source : (outputReady s).regs.get .rcx = (accumulatorSlot s).base
  target : (outputReady s).regs.get .rdx = (outputArea s).base
  stack : (outputReady s).regs.get .rsp = (accumulatorSlot s).base
  memory : (outputReady s).mem = (bodyOutput s).mem
  live : (outputReady s).ms = none

theorem Invocation.output_ready {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : OutputReady c.cpu := by
  have b := c.body
  obtain ⟨src, dst, sp, _, mem, live⟩ := result_cursors (bodyOutput c.cpu) b.resources.live
  exact ⟨src.trans b.stack, dst.trans b.destination, sp.trans b.stack, mem, live⟩

theorem Invocation.output_regs {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (outputCopied c.cpu).rip = powerBase base + 0x11f#64 ∧
      (outputCopied c.cpu).regs.get .rsp = (accumulatorSlot c.cpu).base ∧ (outputCopied c.cpu).ms = none := by
  have b := c.body
  have ready := c.output_ready
  have copied := copy_effect (outputReady c.cpu) ready.live
  refine ⟨?_, (copied.kept .rsp (by decide) (by decide) (by decide)).trans ready.stack, copied.live⟩
  have start : (outputReady c.cpu).rip = (bodyOutput c.cpu).rip + 7#64 :=
    (result_cursors (bodyOutput c.cpu) b.resources.live).2.2.2.1
  change (execute copies (outputReady c.cpu)).rip = _
  rw [copied.pc, start, b.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem Invocation.output_trace {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.authority (bodyOutput c.cpu) (outputEvents c.cpu) (outputCopied c.cpu) := by
  have b := c.body
  have r := c.output_ready
  have loaded := (c.power_prefix.append b.trace).keeps_code (c.codeAccess .power) (c.code .power)
  have copy : DataGrants c.authority copies (outputReady c.cpu) := by
    apply copy_grants 4 _ r.live
    · intro i hi
      rw [r.source]
      change DataPermitted c.authority ⟨false, (totalStack c.cpu).base + BitVec.ofNat 64 48 + BitVec.ofNat 64 (8 * i), 8⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.stack_grant false _ 8 (by omega)
    · intro i hi
      rw [r.target]
      exact region_data _ _ c.outputExtent true c.outputWrite (8 * i) 8 (by change 8 * i + 8 ≤ 32; omega)
  have grants : DataGrants c.authority outputSetup (bodyOutput c.cpu) := by
    apply (data_grants_append _ _ _ _).mpr
    exact ⟨⟨empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, trivial⟩, copy⟩
  have effect : execute outputSetup (bodyOutput c.cpu) = outputCopied c.cpu := by
    rw [outputSetup, execute_append]
    rfl
  exact effect ▸ fragment_replay output_setup_checked b.pc loaded (c.codeAccess .power) grants
    (effect.symm ▸ c.output_regs.2.2)

theorem Invocation.through_output {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.authority c.cpu (throughOutputEvents c.cpu) (outputCopied c.cpu) :=
  (c.power_prefix.append c.body.trace).append c.output_trace

theorem Invocation.output_memory {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    byteView (outputCopied c.cpu).mem = writeWords (byteView (bodyOutput c.cpu).mem) (outputArea c.cpu).base
      (fun i => (byteView (bodyOutput c.cpu).mem).read64 ((accumulatorSlot c.cpu).base + BitVec.ofNat 64 (8 * i))) 4 := by
  have r := c.output_ready
  have src : copyRegion ((outputReady c.cpu).regs.get .rcx) 4 = accumulatorSlot c.cpu :=
    congrArg (fun a => (⟨a, 32⟩ : Region)) r.source
  have dst : copyRegion ((outputReady c.cpu).regs.get .rdx) 4 = outputArea c.cpu :=
    congrArg (fun a => (⟨a, 32⟩ : Region)) r.target
  have exactCopy := copy_memory (outputReady c.cpu) r.live (src.symm ▸ c.slice_valid 48 32 (by decide))
    (dst.symm ▸ c.outputExtent) (by rw [src, dst]; exact fun p h => c.stackOutput p ⟨c.inside_stack 48 32 (by decide) p h.1, h.2⟩)
  change byteView (outputCopied c.cpu).mem = _ at exactCopy
  rw [r.memory, r.source, r.target] at exactCopy
  exact exactCopy

theorem Invocation.output_value {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (readLimbs (outputCopied c.cpu).mem (outputArea c.cpu).base).value = answer c.cpu :=
  (congrArg Crypto.P256.ModAdd.Words.value (copy32_value c.output_memory)).trans c.body.value

theorem Invocation.output_keeps {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Val)
    (outsideOutput : ¬(outputArea c.cpu).Contains p) (outsideWork : ¬(innerFrame c.cpu).Contains p) :
    (byteView (outputCopied c.cpu).mem).cells p = (byteView (initialized c.cpu).mem).cells p :=
  (copy32_frame c.outputExtent rfl c.output_memory p outsideOutput).trans
    (c.body.frame p (c.initial_stack.1.symm ▸ outsideWork))

end Crypto.Kzg.FrPow.X86_64
