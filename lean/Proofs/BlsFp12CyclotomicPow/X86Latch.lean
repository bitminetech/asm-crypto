import Proofs.BlsFp12CyclotomicPow.X86Running
import Proofs.BlsFp12CyclotomicPow.X86BranchEffects

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def latchInstruction (initial : Bool) : Instr :=
  if initial then ⟨.jcc .s 71#64, 2⟩ else ⟨.jcc .ns (-71#64), 2⟩

def latchCode (initial : Bool) : List Instr := [decrement, latchInstruction initial]
def latchOffset (initial : Bool) : Nat := if initial then 0x24c else 0x293
def exitOrLoop (i : Fin 64) : Val := if i.val = 0 then 0x299#64 else 0x252#64

structure LatchResult (original before out : Cpu) (i : Fin 64) : Prop where
  pc : out.rip = original.rip + exitOrLoop i
  counter : out.regs.get .r13 = BitVec.ofNat 64 i.val - 1#64
  state : Running original out
  memory : out.mem = before.mem

theorem latch_run {base : Val} (c : Invocation base) (s : Cpu) (i : Fin 64) (initial : Bool)
    (ready : Running c.cpu s) (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (latchOffset initial))
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) :
    Path c.cpu c.authority s
      [(c.cpu.rip + BitVec.ofNat 64 (latchOffset initial), decrement, []),
       (c.cpu.rip + BitVec.ofNat 64 (latchOffset initial + 4), latchInstruction initial, [])]
      (execute (latchCode initial) s) ∧
      LatchResult c.cpu s (execute (latchCode initial) s) i := by
  let mid := step decrement s
  let out := execute (latchCode initial) s
  have decAt : decodeAt (latchOffset initial) = some decrement := by cases initial <;> decide +kernel
  have front := step_at (ready.context.placed c) ready.live pc (by cases initial <;> decide +kernel)
    (by cases initial <;> decide +kernel) decAt (.scalar ⟨.bin .sub .q (.reg .r13) (.imm 1#64), rfl⟩)
    (show observed s decrement = some [] from rfl) (by simp)
  have stepEff := decrement_effect s ready.live
  have midPC : mid.rip = c.cpu.rip + BitVec.ofNat 64 (latchOffset initial + 4) := by
    change (step decrement s).rip = _
    rw [stepEff]
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
  have midLive : mid.ms = none := by change (step decrement s).ms = _; rw [stepEff]; exact ready.live
  have backAt : decodeAt (latchOffset initial + 4) = some (latchInstruction initial) := by
    cases initial <;> decide +kernel
  have shape : WrapperForm (latchInstruction initial) := by
    cases initial
    · exact .branch .ns (-71#64) 2 rfl
    · exact .branch .s 71#64 2 rfl
  have seen : observed mid (latchInstruction initial) = some [] := by cases initial <;> rfl
  have back := step_at (LinkedReplay.placed front (ready.context.placed c)) midLive midPC
    (by cases initial <;> decide +kernel) (by cases initial <;> decide +kernel) backAt shape seen (by simp)
  have run : Path c.cpu c.authority s [(s.rip, decrement, []), (mid.rip, latchInstruction initial, [])] out := by
    simpa using Path.wrapper (front.append back) (.nil out)
  have facts : out.rip = c.cpu.rip + exitOrLoop i ∧
      out.regs = s.regs.set .r13 (BitVec.ofNat 64 i.val - 1#64) ∧ out.mem = s.mem ∧ out.ms = none := by
    cases initial with
    | false =>
      have target : canonical (s.rip - 65#64) = true := by
        have addr : s.rip - 65#64 = c.cpu.rip + 0x252#64 := by rw [pc]; change c.cpu.rip + 0x293#64 - 65#64 = _; bv_omega
        rw [addr]
        exact wrapper_canonical (ready.context.placed c) 0x252 (by decide +kernel)
      obtain ⟨ret, regs, mem, live⟩ := round_latch s i ready.live counter target
      refine ⟨?_, regs, mem, live⟩
      change out.rip = _ at ret
      rw [ret, pc]
      by_cases zero : i.val = 0 <;> simp [latchOffset, exitOrLoop, zero, BitVec.add_assoc] <;> bv_omega
    | true =>
      have target : canonical (s.rip + 77#64) = true := by
        rw [pc, BitVec.add_assoc]
        exact wrapper_canonical (ready.context.placed c) 0x299 (by decide +kernel)
      obtain ⟨ret, regs, mem, live⟩ := initial_latch s i ready.live counter target
      refine ⟨?_, regs, mem, live⟩
      change out.rip = _ at ret
      rw [ret, pc]
      by_cases zero : i.val = 0 <;> simp [latchOffset, exitOrLoop, zero, BitVec.add_assoc]
  obtain ⟨finalPC, regs, mem, live⟩ := facts
  have reg (r : GPR) (different : r ≠ .r13) : out.regs.get r = s.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ different.symm]
  have ptrs : Pointers c.cpu out := ⟨(reg .rbx (by decide)).trans ready.pointers.output,
    (reg .rbp (by decide)).trans ready.pointers.operand, (reg .r12 (by decide)).trans ready.pointers.word,
    (reg .rsp (by decide)).trans ready.pointers.stack⟩
  exact ⟨by simpa only [pc, midPC] using run, ⟨finalPC, by rw [regs]; simp, ⟨ready.context.of_mem_eq mem, live, ptrs⟩, mem⟩⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
