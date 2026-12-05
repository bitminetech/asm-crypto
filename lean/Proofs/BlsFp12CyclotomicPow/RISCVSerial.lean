import Proofs.BlsFp12CyclotomicPow.RISCVBeginRounds
import Proofs.BlsFp12CyclotomicPow.RISCVZeroSeed
import Proofs.BlsFp12CyclotomicPow.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Mul (values element fromFp12)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : values out.mem (resultRegion c.cpu).base =
    reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu)
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem serial {base : Addr} (c : Invocation base) :
    ∃ out events, Path c.cpu c.cpu events out ∧ NativeResult c out := by
  obtain ⟨entered, pointers, capturePC, captureCtx⟩ := capture_run c
  obtain ⟨branched, saved, ctx, branchPC⟩ := branch_run c _ captureCtx capturePC pointers
  let begin := publicBranch.step (execute capture c.cpu)
  have ready : Running c.cpu begin := ⟨ctx, saved⟩
  obtain ⟨tail, _, main, endCtx, endSP, endPC, result⟩ :
      ∃ tail events, Path c.cpu begin events tail ∧ Context c.cpu tail ∧
        tail.reg 2#5 = (savedArea c.cpu).base ∧
        (tail.pc = c.cpu.pc + 0x5e#64 ∨ tail.pc = c.cpu.pc + 0xd0#64) ∧
        values tail.mem (resultRegion c.cpu).base = fromFp12 (baseValue c.cpu ^ (exponent c.cpu).toNat) := by
    by_cases empty : exponent c.cpu = 0#64
    · rw [if_pos empty] at branchPC
      obtain ⟨out, run, done⟩ := zero_seed c begin ready branchPC
      exact ⟨out, _, run, done.context, done.stack, .inl done.pc, by simpa [empty] using done.value⟩
    · rw [if_neg empty] at branchPC
      obtain ⟨seed, seeded, positive⟩ := positive_seed c begin ready branchPC
      obtain ⟨out, _, run, done⟩ := from_top c seed positive empty
      exact ⟨out, _, seeded.append run, done.state.context, done.state.pointers.sp, .inr done.pc, done.value⟩
  obtain ⟨finishing, restored⟩ := return_run c tail endCtx endSP endPC
  refine ⟨_, _, entered.append (branched.append (main.append finishing)),
    ⟨?_, restored.pc, restored.sp, restored.saved, ?_⟩⟩
  · rw [restored.memory, result]
    rfl
  · intro p noStack noOut
    rw [restored.memory]
    exact endCtx.outside p noStack noOut

#print axioms serial

end Crypto.BlsFp12CyclotomicPow.RISCV64
