import Proofs.BlsFp2Sgn0.X86ADXSecond
import Proofs.BlsFp2Sgn0.X86Emit

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


variable {base : Val} {c : Invocation base}

structure BeforeEmit (c : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  ip : s.rip = secondLink base
  sp : stack s = (scratch c.cpu).base
  output : s.regs.get .rbx = (outputRegion c.cpu).base
  value : s.regs.get .r12 ||| (s.mem.readSize .q (s.regs.get .rsp) &&& s.regs.get .r13) =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes

theorem second_returns {s t : Cpu} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    (f : AfterFirst c s) (lo : ComponentResult g s) (hi : ComponentResult h t) {a b : List Event}
    (first : LinkedReplay (family base) c.authority c.cpu a (calledFirst c))
    (second : LinkedReplay (family base) c.authority c.cpu b (calledSecond c s)) :
    BeforeEmit c t := by
  have position : stack (calledSecond c s) + 8#64 = (scratch c.cpu).base := by
    rw [h.sp, scratch_address]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [show -(112#64) + 8#64 = -(104#64) by decide +kernel]
  have atStack : stack t = (scratch c.cpu).base := hi.stack.trans position
  refine ⟨hi.live, hi.returns.trans (second_return_slot c s), atStack,
    (hi.saved 0).trans (second_output_pointer f), ?_⟩
  have parity : t.regs.get .r12 = parityBit (readLimbs s.mem (scratch c.cpu).base) :=
    (hi.saved 2).trans (second_low_parity f)
  have zero : t.regs.get .r13 = zeroBit (readLimbs s.mem (scratch c.cpu).base) :=
    (hi.saved 3).trans (second_low_zero f)
  have low := lo.bytes
  have high := hi.bytes
  rw [coefficient_preserved first false] at low
  rw [coefficient_preserved second true] at high
  rw [parity, zero, show t.regs.get .rsp = _ from atStack]
  change parityBit (readLimbs s.mem (scratch c.cpu).base) |||
    ((readLimbs t.mem (scratch c.cpu).base).w0 &&& zeroBit (readLimbs s.mem (scratch c.cpu).base)) = _
  rw [combine, low, high, reference_normalized]
  · exact (Crypto.BlsFpNeg.ofLE_words _).trans_lt c.lowCanonical
  · exact (Crypto.BlsFpNeg.ofLE_words _).trans_lt c.highCanonical

def emitted (s : Cpu) := execute emit s

structure EmitResult (c : Invocation base) (start after : Cpu) : Prop where
  live : after.ms = none
  ip : after.rip = base + BitVec.ofNat 64 125
  sp : stack after = (scratch c.cpu).base
  word : after.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  exterior : ∀ p, ¬(outputRegion c.cpu).Contains p → after.mem.read p = start.mem.read p

theorem emit_result {s : Cpu} (ready : BeforeEmit c s) : EmitResult c s (emitted s) := by
  have effect : Emitted s (emitted s) := emit_effect s ready.live
  refine ⟨effect.live, ?_, effect.stack.trans ready.sp, ?_, ?_⟩
  · rw [effect.pc, ready.ip, secondLink, BitVec.add_assoc]
    rfl
  · rw [effect.memory, ready.output, ready.value, read64_write64]
  · intro p outside
    rw [effect.memory, ready.output]
    exact store64_outside _ _ _ _ (caller_outside_delta _ c.outputValid p outside)

end Crypto.BlsFp2Sgn0.X86_64.ADX
