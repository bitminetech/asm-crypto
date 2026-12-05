import Proofs.BlsFp12CyclotomicPow.X86BeginRounds
import Proofs.BlsFp12CyclotomicPow.X86ZeroReplay

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.BlsFp12Mul (values fromFp12)

structure NativeResult {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : values (byteView out.mem) (resultRegion call.cpu).base =
    reference (BlsFp12Mul.element (byteView call.cpu.mem) (baseRegion call.cpu).base) (exponent call.cpu)
  returns : out.rip = call.cpu.mem.readSize .q (link call.cpu).base
  live : out.ms = none
  stackPointer : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  frame : ∀ p, ¬(stack call.cpu).Contains p → ¬(resultRegion call.cpu).Contains p →
    out.mem.read p = call.cpu.mem.read p

theorem serial {base : Val} (c : Invocation base) :
    ∃ out events, Path c.cpu c.authority c.cpu events out ∧ NativeResult c out := by
  obtain ⟨entered, placed, captured⟩ := capture_run c
  obtain ⟨tested, _, pointers, live, mem, branch⟩ := dispatch_run c captured placed
  let begin := Crypto.ChaCha20.X86_64.execute dispatch (captureState c.cpu)
  have ready : Running c.cpu begin := ⟨(initialContext c _ captured.memory).of_mem_eq mem, live, pointers⟩
  obtain ⟨tail, active, main, ctx, retStack, retLive, endPC, result⟩ :
      ∃ tail active, Path c.cpu c.authority begin active tail ∧
        Context c.cpu tail ∧ tail.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 ∧ tail.ms = none ∧
        (tail.rip = c.cpu.rip + 0x22c#64 ∨ tail.rip = c.cpu.rip + 0x669#64) ∧
        values (byteView tail.mem) (resultRegion c.cpu).base =
          fromFp12 (baseValue c.cpu ^ (exponent c.cpu).toNat) := by
    by_cases empty : exponent c.cpu = 0#64
    · rw [if_pos empty] at branch
      obtain ⟨run, zero⟩ := zero_run c begin ready.context ready.pointers ready.live branch
      exact ⟨_, _, run, zero.context, zero.stack, zero.live, .inl zero.pc, by simpa [empty] using zero.value⟩
    · rw [if_neg empty] at branch
      obtain ⟨seeded, seed⟩ := positive_run c begin ready branch
      obtain ⟨out, rest, loopRun, complete⟩ := from_top c _ seed empty
      exact ⟨out, _, seeded.append loopRun, complete.state.context, complete.state.pointers.stack,
        complete.state.live, .inr complete.pc, complete.value⟩
  obtain ⟨returnPath, returned⟩ := return_run_at c
    ⟨retStack, retLive, ctx.link c, ctx.saved⟩ (ctx.placed c) endPC
  have all := entered.append (tested.append (main.append returnPath))
  refine ⟨_, _, all, ⟨?_, returned.pc, returned.live, returned.sp, returned.saved, all.platform, ?_⟩⟩
  · rw [returned.memory, result]
    rfl
  · intro p stack output
    rw [returned.memory]
    exact ctx.outside p stack output

#print axioms serial

end Crypto.BlsFp12CyclotomicPow.X86_64
