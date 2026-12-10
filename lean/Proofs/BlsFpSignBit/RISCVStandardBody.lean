import Proofs.BlsFpSignBit.RISCVStandardArithmetic
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpSignBit.Standard
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpNeg (Words subLimbs modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord)

def modulusPointer (s : CPU) : Addr := s.pc + BitVec.ofInt 64 (riscvModulusDelta - 36)
def loadStage : List Op := loadInput ++ locateModulus ++ [clearBorrow]
def loaded (s : CPU) := execute loadStage s

structure LoadFacts (s t : CPU) : Prop where
  values : inputs t = readLimbs s.mem (s.reg 2#5)
  pointer : t.reg 29#5 = modulusPointer s
  clear : t.reg 5#5 = 0#64
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 22#64

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem loads_effect (s : CPU) : LoadFacts s (loaded s) := by
  constructor <;>
    simp (config := {decide := true}) [loadStage, loaded, loadInput, inputRegs, locateModulus, clearBorrow,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, List.zipIdx, inputs, readLimbs, Crypto.RISCV64.Width.load,
      modulusPointer, riscvModulusDelta, BitVec.add_assoc]

def compared (s : CPU) := execute compare (clearBorrow.step s)

private theorem clear_effect (s : CPU) :
    clearBorrow.step s = (s.advance 2).put 5#5 0#64 := by
  change (s.advance 2).put 5#5 (s.reg 0#5) = _
  exact congrArg ((s.advance 2).put 5#5) (show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s)

private structure CompareFacts (before after : CPU) : Prop where
  carry : after.reg 5#5 = flagWord (subLimbs (differences before) (inputs before)).2
  memory : after.mem = before.mem
  pc : after.pc = before.pc + 98#64
  stack : after.reg 2#5 = before.reg 2#5
  output : after.reg 9#5 = before.reg 9#5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem compare_reset_effect (s reset : CPU) (shape : reset = (s.advance 2).put 5#5 0#64) :
    CompareFacts s (execute compare reset) := by
  have clear : reset.reg 5#5 = 0#64 := by
    rw [shape]
    simp [Crypto.RISCV64.reg_put]
  obtain ⟨carry, memory, pc, stack, out⟩ := compare_effect reset clear
  have input : inputs reset = inputs s := by
    rw [shape]
    simp (config := {decide := true}) [inputs, Crypto.RISCV64.reg_put]
  have difference : differences reset = differences s := by
    rw [shape]
    simp (config := {decide := true}) [differences, Crypto.RISCV64.reg_put]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact carry.trans (by rw [input, difference])
  · calc
      _ = reset.mem := memory
      _ = ((s.advance 2).put 5#5 0#64).mem := congrArg CPU.mem shape
      _ = s.mem := rfl
  · calc
      _ = reset.pc + 96#64 := pc
      _ = (s.pc + 2#64) + 96#64 := congrArg (fun c : CPU => c.pc + 96#64) shape
      _ = _ := by rw [BitVec.add_assoc]; rfl
  · apply stack.trans
    rw [shape]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · apply out.trans
    rw [shape]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]

theorem compare_after_clear (s : CPU) :
    (compared s).reg 5#5 = flagWord (subLimbs (differences s) (inputs s)).2 ∧
      (compared s).mem = s.mem ∧ (compared s).pc = s.pc + 98#64 ∧
      (compared s).reg 2#5 = s.reg 2#5 ∧ (compared s).reg 9#5 = s.reg 9#5 := by
  have c : CompareFacts s (compared s) := compare_reset_effect s (clearBorrow.step s) (clear_effect s)
  exact ⟨c.carry, c.memory, c.pc, c.stack, c.output⟩

def signed (s : CPU) := execute body s

structure SignFacts (s : CPU) : Prop where
  memory : (signed s).mem = s.mem.write64 (s.reg 9#5) (signWord (readLimbs s.mem (s.reg 2#5)))
  stack : (signed s).reg 2#5 = s.reg 2#5
  pc : (signed s).pc = s.pc + 268#64

private theorem flag_bv (flag : Bool) : flagWord flag = BitVec.ofNat 64 flag.toNat := by
  cases flag <;> rfl

private theorem emit_shape (s : CPU) : emit.step s = (s.advance 4).write
    (s.mem.write64 (s.reg 9#5) (s.reg 5#5)) := by
  change (s.advance 4).write (Crypto.RISCV64.Width.double.store s.mem (s.reg 9#5 + 0#64) (s.reg 5#5)) = _
  simp only [BitVec.add_zero, Crypto.RISCV64.Width.store]

theorem load_stage_state (s : CPU) : execute loadStage s = loaded s := rfl
private theorem execute_first (op : Op) (rest : List Op) (s : CPU) :
    execute (op :: rest) s = execute rest (op.step s) := rfl

theorem compare_stage_state (s : CPU) : execute (clearBorrow :: compare) s = compared s := by
  unfold compared
  exact execute_first clearBorrow compare s
private theorem single_step_state (op : Op) (s : CPU) : execute [op] s = op.step s := rfl

attribute [local irreducible] signed compared loaded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem sign_effect (s : CPU) (modulus : readLimbs s.mem (modulusPointer s) = modulusWords) :
    SignFacts s := by
  have first := loads_effect s
  let differenceState := execute difference (loaded s)
  have diff := difference_effect (loaded s) first.clear
  let comparison := compared differenceState
  have cmp := compare_after_clear differenceState
  have data : comparison.reg 5#5 = signWord (readLimbs s.mem (s.reg 2#5)) := by
    change (compared (execute difference (loaded s))).reg 5#5 = _
    rw [cmp.1, diff.1, diff.2.2.2.2.1, first.values, first.memory, first.pointer, modulus, flag_bv, signWord]
  have shape : signed s = emit.step comparison := by
    have split : body = loadStage ++ (difference ++ ((clearBorrow :: compare) ++ [emit])) := by
      simp only [body, loadStage, List.append_assoc, List.nil_append, List.cons_append]
    unfold signed
    simp only [split, execute_append, load_stage_state, compare_stage_state, single_step_state]
    rfl
  constructor <;> rw [shape, emit_shape]
  · change comparison.mem.write64 (comparison.reg 9#5) (comparison.reg 5#5) = _
    rw [data, show comparison.mem = _ from cmp.2.1.trans (diff.2.2.1.trans first.memory),
      show comparison.reg 9#5 = _ from cmp.2.2.2.2.trans (diff.2.2.2.2.2.2.trans first.output)]
  · exact cmp.2.2.2.1.trans (diff.2.2.2.2.2.1.trans first.stack)
  · change comparison.pc + 4#64 = _
    rw [show comparison.pc = _ from cmp.2.2.1, diff.2.2.2.1, first.pc]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsFpSignBit.RISCV64.StandardCall
