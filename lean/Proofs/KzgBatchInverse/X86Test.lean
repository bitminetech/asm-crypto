import Proofs.KzgBatchInverse.X86Locate
import Proofs.KzgBatchInverse.X86Setup
import Proofs.KzgBatchInverse.Zero

namespace Crypto.Kzg.BatchInverse.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord load_word_effect)
open Crypto.X86_64 (byteView byteView_read64)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def foldWord (offset : Nat) : Instr :=
  ⟨.bin .or .q (.reg .rax) (.mem (fromReg .r14 (BitVec.ofNat 64 offset))),4⟩

def reduceInput := [loadWord .rax .r14 0#64 3,foldWord 8,foldWord 16,foldWord 24]

theorem test_bytes : testForward = reduceInput ++ [⟨.jcc .e 56#64,2⟩] ∧
    testBack = reduceInput ++ [⟨.jcc .ne 19#64,2⟩] := by decide +kernel

theorem or_mem_effect (s : Cpu) (offset : Nat) (live : s.ms = none) :
    step (foldWord offset) s =
      let v := s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .r14 + BitVec.ofNat 64 offset)
      { s with
        regs := s.regs.set .rax v
        flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 4#64 } := by
  rw [foldWord, step_or_reg_op .q .rax false _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, fromReg, Value.trunc_q,
    Value.writeView_q, BitVec.add_comm]


def inputValue (s : Cpu) := residue (byteView s.mem) (s.regs.get .r14)

structure Reduced (s t : Cpu) : Prop where
  live : t.ms = none
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 15#64
  stable : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  zero : Cc.e.eval t.flags = (inputValue s == 0)

private theorem logic_zero (w : Val) (b : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q w b f) = (w == 0#64) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
  bv_kernel

theorem reduce_effect (s : Cpu) (live : s.ms = none) : Reduced s (execute reduceInput s) := by
  simp only [reduceInput,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live, or_mem_effect _ 8 (by exact live),
    or_mem_effect _ 16 (by exact live), or_mem_effect _ 24 (by exact live)]
  refine ⟨live,rfl,?_,?_,?_⟩
  · simp [BitVec.add_assoc]
  · intro r h
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  · have read (m : Arm64.Memory) (a : Val) : (combined m a == 0#64) = (residue m a == 0) :=
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,combined_zero])
    simp (config := {decide := true}) only [logic_zero,Regs.get_set_same,Regs.get_set_ne _ _ _ _
      (by decide : GPR.rax ≠ GPR.r14),byteView_read64,BitVec.add_zero]
    exact read (byteView s.mem) (s.regs.get .r14)

structure Tested (s t : Cpu) (delta : Val) : Prop where
  live : t.ms = none
  memory : t.mem = s.mem
  pc : t.rip = s.rip + delta
  stable : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r

theorem test_forward (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 73#64) = true) :
    Tested s (execute testForward s) (if inputValue s = 0 then 73#64 else 17#64) := by
  let t := execute reduceInput s
  have h : Reduced s t := reduce_effect s live
  have jump : t.rip + 2#64 + 56#64 = s.rip + 73#64 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  rw [test_bytes.1,execute_append]
  change Tested s (step ⟨.jcc .e 56#64,2⟩ t) _
  rw [step_jcc _ _ h.live (by intro _; rwa [jump])]
  refine ⟨h.live,h.memory,?_,h.stable⟩
  have z := h.zero
  simp only [Cc.eval] at z
  by_cases iszero : inputValue s = 0 <;>
    simp [Cc.eval,z,iszero,h.pc,BitVec.add_assoc]

theorem test_back (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 36#64) = true) :
    Tested s (execute testBack s) (if inputValue s = 0 then 17#64 else 36#64) := by
  let t := execute reduceInput s
  have h : Reduced s t := reduce_effect s live
  have jump : t.rip + 2#64 + 19#64 = s.rip + 36#64 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  rw [test_bytes.2,execute_append]
  change Tested s (step ⟨.jcc .ne 19#64,2⟩ t) _
  rw [step_jcc _ _ h.live (by intro _; rwa [jump])]
  refine ⟨h.live,h.memory,?_,h.stable⟩
  have z := h.zero
  simp only [Cc.eval] at z
  by_cases iszero : inputValue s = 0 <;>
    simp [Cc.eval,z,iszero,h.pc,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
