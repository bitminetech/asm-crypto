import Proofs.Ed25519Freeze.RISCV64Arithmetic
import Proofs.X25519Add.RISCV64Serial

namespace Crypto.Ed25519.Freeze.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (memoryWords scalar writeWords execute_append)

set_option maxRecDepth 8192 in
private theorem stores_effect (s : CPU) :
    let out := execute (stores ++ [success, scalar .ret 2]) s
    out.mem = writeWords s (s.reg 11#5) (outputWords s) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 := by
  simp (config := {decide := true}) [stores, success, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, writeWords, outputWords,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

private def arithmeticBody : List Op := loads ++ fold ++ fold ++ addOffset ++ select

private theorem prefix_sequence (s : CPU) :
    execute arithmeticBody s =
      execute select (execute addOffset (execute fold (execute fold (execute loads s)))) := by
  simp only [arithmeticBody, List.append_assoc, execute_append]

set_option maxRecDepth 8192 in
private theorem load_effect (s : CPU) : outputWords (execute loads s) = memoryWords s (s.reg 10#5) ∧ (execute loads s).reg 6 = 19 := by
  simp (config := {decide := true}) [loads, outputWords, memoryWords, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]

private theorem prefix_effect (s : CPU) :
    outputWords (execute arithmeticBody s) = reduceWords (memoryWords s (s.reg 10#5)) := by
  rw [prefix_sequence, select_effect, (addOffset_effect _).1, (addOffset_effect _).2,
    (fold_effect _ (fold_effect _ (load_effect s).2).2).1,
    (fold_effect _ (load_effect s).2).1, (load_effect s).1, reduceWords]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem prefix_retains_memory (s : CPU) : (execute arithmeticBody s).mem = s.mem := by
  rw [prefix_sequence]
  have load (q : CPU) : (execute loads q).mem = q.mem := by rfl
  have foldMem (q : CPU) : (execute fold q).mem = q.mem := by
    simp [fold, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  have offset (q : CPU) : (execute addOffset q).mem = q.mem := by
    simp [addOffset, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  have choose (q : CPU) : (execute select q).mem = q.mem := by
    simp [select, selectLimb, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  rw [choose, offset, foldMem, foldMem, load]

private def preserves (r : Reg) (op : Op) : Bool := decide (op.target ≠ some r)

private theorem execute_keeps {ops : List Op} {r : Reg} (s : CPU)
    (safe : ops.all (preserves r) = true) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, preserves, decide_eq_true_eq] at safe
    change (execute rest (op.step s)).reg r = s.reg r
    exact (ih _ safe.2).trans (op.keeps_register s r safe.1)

private theorem sequence (s : CPU) :
    execute program s = execute (stores ++ [success, scalar .ret 2]) (execute arithmeticBody s) := by
  simp only [program, arithmeticBody, List.append_assoc, execute_append]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem serial (s : CPU) :
    let input := memoryWords s (s.reg 10#5)
    let answer := reduceWords input
    let out := execute program s
    out.mem = writeWords s (s.reg 11#5) answer ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 ∧ Canonical input.bytes answer.bytes := by
  let middle := execute arithmeticBody s
  have result := prefix_effect s
  have memory : middle.mem = s.mem := prefix_retains_memory s
  have resultAddr : middle.reg 11#5 = s.reg 11#5 := execute_keeps s (by decide +kernel)
  have returnAddr : middle.reg 1#5 = s.reg 1#5 := execute_keeps s (by decide +kernel)
  obtain ⟨stored, returned, zero⟩ := stores_effect middle
  change (execute (stores ++ [success, scalar .ret 2]) middle).mem =
    writeWords middle (middle.reg 11#5) (outputWords middle) at stored
  dsimp only
  rw [sequence]
  refine ⟨?_, returned.trans (congrArg (fun pc : Addr => pc &&& ~~~(1#64)) returnAddr), zero, canonical_words _⟩
  change _ = writeWords s _ _
  rw [stored, resultAddr, result]
  simp only [writeWords, memory]

end Crypto.Ed25519.Freeze.RISCV64
