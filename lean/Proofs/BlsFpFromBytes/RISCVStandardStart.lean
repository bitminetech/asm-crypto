import Proofs.BlsFpFromBytes.RISCVStandardRead
import Proofs.BlsFpCanonical.RISCVFrame

namespace Crypto.BlsFpFromBytes.StandardRISCV64

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.BlsFpFromBytes.Standard
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64 (framed frame_enter frameMemory frameBase prologue)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpToBytes (reverseWords)

def savedDestination (s : CPU) : CPU :=
  {((framed s).put 9#5 (s.reg 11#5)) with pc := s.pc + 30#64}

def loaded (s : CPU) : CPU := execute inputLoads (savedDestination s)

theorem save_destination (s : CPU) :
    (scalar (.add 9 0 11) 2).step (framed s) = savedDestination s := by
  simp (config := {decide := true}) [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, framed, savedDestination,
    CPU.advance, CPU.reg, CPU.put, BitVec.add_assoc]

theorem prefix_effect (s : CPU) : execute loadPrefix s = loaded s := by
  rw [loadPrefix, execute_append, execute_append, frame_enter]
  change execute inputLoads ((scalar (.add 9 0 11) 2).step (framed s)) = _
  rw [save_destination]; rfl

theorem saved_input (s : CPU) : (savedDestination s).reg 10#5 = s.reg 10#5 := by
  simp (config := {decide := true}) [savedDestination, framed, CPU.reg, CPU.put]

theorem loaded_pc (s : CPU) : (loaded s).pc = s.pc + 474#64 := by
  rw [loaded, (input_effect (savedDestination s)).pc]
  change s.pc + 30#64 + 444#64 = _
  rw [BitVec.add_assoc]; rfl

theorem loaded_words (s : CPU) :
    inputRegs (loaded s) = reverseWords (readLimbs (frameMemory s) (s.reg 10#5)) := by
  have fact := (input_effect (savedDestination s)).words
  rw [saved_input] at fact
  exact fact

theorem loaded_memory (s : CPU) : (loaded s).mem = frameMemory s :=
  (input_effect (savedDestination s)).memory

def modulusAt (base : Addr) : Addr := base + BitVec.ofNat 64 riscvPoolDelta

def located (s : CPU) : CPU :=
  let u := loaded s
  {((u.put 29#5 (modulusAt s.pc)).put 5#5 0#64) with pc := s.pc + 484#64}

theorem loaded_reg (s : CPU) (r : Reg) (keep : inputLoads.all (fun op => !(op.target == some r)) = true) :
    (loaded s).reg r = (savedDestination s).reg r := by
  have h (ops : List Op) (u : CPU) (allowed : ops.all (fun op => !(op.target == some r)) = true) :
      (execute ops u).reg r = u.reg r := by
    induction ops generalizing u with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at allowed
      exact (ih (i.step u) allowed.2).trans (i.keeps_register u r allowed.1)
  unfold loaded
  exact h inputLoads (savedDestination s) keep

attribute [local irreducible] loaded

theorem located_pc (s : CPU) : (located s).pc = s.pc + 484#64 := rfl

theorem located_memory (s : CPU) : (located s).mem = frameMemory s := loaded_memory s

theorem locate_effect (s : CPU) : execute locate (loaded s) = located s := by
  simp (config := {decide := true}) [locate, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, located, CPU.advance,
    CPU.reg, CPU.put, Vector.set_set, loaded_pc, modulusAt, riscvPoolDelta, BitVec.add_assoc]

theorem located_carry (s : CPU) : (located s).reg 5#5 = 0#64 := by
  simp (config := {decide := true}) [located, CPU.reg, CPU.put]

theorem located_words (s : CPU) :
    inputRegs (located s) = reverseWords (readLimbs (frameMemory s) (s.reg 10#5)) := by
  simpa (config := {decide := true}) [located, inputRegs, CPU.reg, CPU.put] using loaded_words s

theorem located_pool (s : CPU) : (located s).reg 29#5 = modulusAt s.pc := by
  simp (config := {decide := true}) [located, CPU.reg, CPU.put]

theorem located_reg (s : CPU) (r : Reg) (notPool : r ≠ 29#5) (notCarry : r ≠ 5#5) :
    (located s).reg r = (loaded s).reg r := by
  change (((loaded s).put 29#5 (modulusAt s.pc)).put 5#5 0#64).reg r = _
  by_cases zero : r = (0 : Reg)
  · subst r
    rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · simp only [Crypto.RISCV64.reg_put, if_neg zero, if_neg notCarry, if_neg notPool]

def comparedState (s : CPU) : CPU := execute compareLimbs (located s)
def decided (s : CPU) : CPU := test.step (comparedState s)

theorem before_effect (s : CPU) : execute beforeTest s = comparedState s := by
  rw [beforeTest, execute_append, execute_append, prefix_effect, locate_effect]; rfl

theorem compared_effect (s : CPU) : Comparison (located s) (comparedState s) :=
  compare_effect _ (located_carry s)

attribute [local irreducible] test comparedState

theorem decided_effect (s : CPU) : execute (beforeTest ++ [test]) s = decided s := by
  rw [execute_append, before_effect]; rfl


end Crypto.BlsFpFromBytes.StandardRISCV64
