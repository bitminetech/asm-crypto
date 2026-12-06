import Models.Ed25519ScalarMulImage
import Proofs.P256ModMul.RISCVTrace
import Proofs.P256ModMul.RISCVSerial

namespace Crypto.Ed25519.ScalarMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op execute PublicFlow observations publicPath public_path)
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.P256.ModMul.RISCV64 (initialRegisters stackSaves restore Inputs SerialResult computed_output)

def move (dst src : Reg) : Op := scalar (.add dst 0 src) 2

def reorder : List Op := [move 5 10, move 10 13, move 13 12, move 12 11, move 11 5]

def reordered (s : CPU) := execute reorder s

def setStatus : Op := scalar (.addi 10 0 0) 2

private def old := Crypto.P256.ModMul.RISCV64.program

def core := (old.take (old.length - restore.length)).drop stackSaves.length

def program := stackSaves ++ reorder ++ core ++ [setStatus] ++ restore

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checkedDecode : Crypto.Ed25519.ScalarMulImage.RISCV64.instructions.mapM
    Crypto.Poly1305.RISCV64.decodeChunk = some program ∧ program.length = 401 := by decide +kernel

theorem run_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

set_option maxRecDepth 32768 in
theorem split_old : old = stackSaves ++ core ++ restore := by decide +kernel

theorem reorder_effect (s : CPU) (r : Reg) : (reordered s).reg r =
    if r = 0 then 0 else if r = 5 then s.reg 10 else if r = 10 then s.reg 13 else
    if r = 11 then s.reg 10 else if r = 12 then s.reg 11 else if r = 13 then s.reg 12 else s.reg r := by
  by_cases h0 : r = 0 <;> by_cases h5 : r = 5 <;> by_cases h10 : r = 10 <;>
    by_cases h11 : r = 11 <;> by_cases h12 : r = 12 <;> by_cases h13 : r = 13 <;>
    simp_all (config := {decide := true}) [reordered, reorder, move, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  all_goals rfl

theorem reorder_memory (s : CPU) : (reordered s).mem = s.mem := rfl

theorem reorder_pc (s : CPU) : (reordered s).pc = s.pc + 10#64 := by
  simp [reordered, reorder, move, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

private theorem eq_cpu {a b : CPU} (pc : a.pc = b.pc) (mem : a.mem = b.mem)
    (regs : ∀ i : Fin 32, a.regs[i.val] = b.regs[i.val]) : a = b := by
  have files : a.regs = b.regs := Vector.ext (fun i valid => regs ⟨i, valid⟩)
  cases a
  cases b
  cases pc
  cases mem
  cases files
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem reorder_saves (s : CPU) : reordered (execute stackSaves s) = execute stackSaves (reordered s) := by
  have left := Crypto.P256.ModMul.RISCV64.stack_effect s
  have right := Crypto.P256.ModMul.RISCV64.stack_effect (reordered s)
  apply eq_cpu
  · rw [reorder_pc, left.2.1, right.2.1, reorder_pc]
  · rw [reorder_memory, left.1, right.1]
    simp (config := {decide := true}) [Crypto.P256.ModMul.RISCV64.savedMemory,
      Crypto.P256.ModMul.RISCV64.saveRegs, Crypto.P256.ModMul.RISCV64.savedStack,
      reorder_memory, reorder_effect]
  · intro i
    have general (n : Nat) : n < 32 → (reordered (execute stackSaves s)).regs[n]! =
        (execute stackSaves (reordered s)).regs[n]! := by
      intro bound
      interval_cases n <;>
        simp (config := {decide := true}) [stackSaves, Crypto.P256.ModMul.RISCV64.allocate,
          Crypto.P256.ModMul.RISCV64.saveRegs, Crypto.P256.ModMul.RISCV64.saveInstruction,
          reordered, reorder, move, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          CPU.write, CPU.advance, CPU.put, CPU.reg]
    simpa using general i.val i.isLt

set_option maxRecDepth 8192 in
private theorem status_restore (s : CPU) :
    execute restore (setStatus.step s) = (execute restore s).put 10 0 := by
  apply eq_cpu
  · simp (config := {decide := true}) [restore, setStatus, Crypto.P256.ModMul.RISCV64.load,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
  · rfl
  · intro i
    have general (n : Nat) : n < 32 → (execute restore (setStatus.step s)).regs[n]! =
      ((execute restore s).put 10 0).regs[n]! := by
      intro bound
      interval_cases n <;>
        simp (config := {decide := true}) [restore, setStatus, Crypto.P256.ModMul.RISCV64.load,
          execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
          Crypto.RISCV64.Instruction.step, CPU.write, CPU.advance, CPU.put, CPU.reg]
    simpa using general i.val i.isLt

theorem reorderedSaves (s : CPU) : execute reorder (execute stackSaves s) = execute stackSaves (reordered s) :=
  reorder_saves s

theorem execute_eq (s : CPU) : execute program s = (execute old (reordered s)).put 10 0 := by
  simp only [program, split_old, run_append]
  rw [show execute reorder (execute stackSaves s) = execute stackSaves (reordered s) from reorder_saves s]
  exact status_restore _

private def publicRegisters := 0#5 :: initialRegisters

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem publicCode : (publicPath program publicRegisters).isSome = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem public_trace {s t : CPU} (same : PublicFlow initialRegisters s t) :
    observations program s = observations program t := by
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp publicCode
  have extended : PublicFlow publicRegisters s t := by
    refine ⟨same.pc, ?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | old
    · rfl
    · exact same.regs r old
  exact (public_path checked extended).1

end Crypto.Ed25519.ScalarMul.RISCV64
