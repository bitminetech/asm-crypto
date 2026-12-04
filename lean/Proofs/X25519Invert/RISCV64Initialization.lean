import Proofs.X25519Invert.RISCV64Copy
import Proofs.X25519Invert.RISCV64Value

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Mul.RISCV64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def setDestination : Op := scalar (.add 9#5 0#5 10#5) 2

def setAccumulator : List Op :=
  [scalar (.addi 5#5 0#5 1#64) 2, scalar (.store .double 5#5 2#5 32#64) 2,
   scalar (.store .double 0#5 2#5 40#64) 2, scalar (.store .double 0#5 2#5 48#64) 2,
   scalar (.store .double 0#5 2#5 56#64) 2, scalar (.addi 18#5 0#5 254#64) 4]

theorem initialize_split : initializeBody = [setDestination] ++ copyPrefix 11#5 2#5 0 0 4 2 4 ++ setAccumulator := by
  decide +kernel

theorem finish_split : finish = copyPrefix 2#5 9#5 32 0 2 4 4 := by decide +kernel

private theorem execute_append (one two : List Op) (s : CPU) : execute (one ++ two) s = execute two (execute one s) := by
  simp only [execute, List.foldl_append]

theorem set_destination (s : CPU) : setDestination.step s = (s.advance 2).put 9#5 (s.reg 10#5) := by
  change (s.advance 2).put 9#5 (0#64 + s.reg 10#5) = _
  rw [BitVec.zero_add]

set_option maxRecDepth 8192 in
private theorem accumulator_init (s : CPU) :
    let out := execute setAccumulator s
    out.mem = writeWords s.mem (s.reg 2#5 + 32#64) (nthWord (⟨1, 0, 0, 0⟩ : Words)) 4 ∧
      out.reg 18#5 = 254#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [setAccumulator, scalar, execute, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    CPU.write, CPU.advance, CPU.put, CPU.reg, nthWord, writeWords, BitVec.add_assoc]

private theorem init_control (s : CPU) : (execute initializeBody s).pc = s.pc + 40#64 := by
  have expanded : initializeBody = [setDestination] ++
      (loadInput 0 ++ loadInput 1 ++ loadInput 2 ++ loadInput 3) ++ setAccumulator := by decide +kernel
  simp (config := {decide := true}) [expanded, loadInput, setDestination, setAccumulator, scalar, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.write, CPU.advance, CPU.put, BitVec.add_assoc]

theorem initialization_effect (s : CPU)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.reg 11#5 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) - s.reg 2#5).toNat) :
    let out := execute initializeBody s
    out.mem = initializationWrites s ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 10#5 ∧
      out.reg 18#5 = 254#64 ∧ out.pc = s.pc + 40#64 := by
  let ready := setDestination.step s
  let copied := execute (copyPrefix 11#5 2#5 0 0 4 2 4) ready
  have args (r : Reg) (other : r ≠ 9#5) : ready.reg r = s.reg r := by
    change (setDestination.step s).reg r = _
    rw [set_destination]
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [Crypto.RISCV64.reg_put, other, zero]
  have readyMem : ready.mem = s.mem := rfl
  have dest : ready.reg 9#5 = s.reg 10#5 := by
    change (setDestination.step s).reg 9#5 = _
    rw [set_destination]
    simp [Crypto.RISCV64.reg_put]
  have copy := copy_prefix ready 11#5 2#5 0 0 4 2 4 (by decide) (by decide) (by
    intro i hi j
    rw [args _ (by decide), args _ (by decide)]
    simpa only [Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart i hi j)
  have copyStack := (copy.regs 2#5 (by decide)).trans (args _ (by decide))
  obtain ⟨memory, count, stack, out, _⟩ := accumulator_init copied
  have control := init_control s
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, control⟩
  all_goals rw [initialize_split, execute_append, execute_append]
  · change (execute setAccumulator copied).mem = _
    rw [memory, copyStack, copy.memory, readyMem, args _ (by decide : (2#5 : Reg) ≠ 9#5),
      args _ (by decide : (11#5 : Reg) ≠ 9#5)]
    simp [initializationWrites, initializationInput, memoryWords, nthWord, writeWords, BitVec.add_assoc]
  · exact stack.trans copyStack
  · exact out.trans ((copy.regs 9#5 (by decide)).trans dest)
  · exact count

theorem finish_effect (s : CPU)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - s.reg 9#5).toNat) :
    let out := execute finish s
    out.mem = writeWords s.mem (s.reg 9#5) (nthWord (accumulator s)) 4 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 24#64 := by
  have copy := copy_prefix s 2#5 9#5 32 0 2 4 4 (by decide) (by decide) (by
    intro i hi j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart i hi j)
  refine ⟨?_, ?_, (finish_control s).1⟩
  · rw [finish_split, copy.memory]
    simp [accumulator, memoryWords, nthWord, writeWords, BitVec.add_assoc]
  · rw [finish_split]
    exact copy.regs _ (by decide)

end Crypto.X25519.Invert.RISCV64
