import Proofs.BlsFpMul.RISCVRound
import Proofs.KzgFrMul.RISCVABI

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.RISCV64 (stackSaves savedMemory savedStack stack_effect)

def loadInputs : List Op := entry.drop 10

private theorem entry_shape : entry = stackSaves ++ loadInputs := by decide +kernel

def loadWords (m : Memory) (p : Addr) : List Addr :=
  [m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64),
    m.read64 (p + 32#64), m.read64 (p + 40#64)]

structure LoadedInputs (s out : CPU) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 38#64
  output : out.reg 10 = s.reg 10
  right : out.reg 12 = s.reg 12
  link : out.reg 1 = s.reg 1
  stack : out.reg 2 = s.reg 2
  table : out.reg 23 = s.pc + 46212#64
  left : inputWords out = loadWords s.mem (s.reg 11)
  clear : pack (shiftedWords out) = 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem load_shape : loadInputs =
    [scalar (.load .double 13 11 0) 2, scalar (.load .double 14 11 8) 2,
      scalar (.load .double 15 11 16) 2, scalar (.load .double 16 11 24) 4,
      scalar (.load .double 17 11 32) 4, scalar (.load .double 8 11 40) 2,
      scalar (.auipc 23 45056) 4, scalar (.addi 23 23 1140) 4,
      scalar (.addi 5 0 0) 2, scalar (.addi 6 0 0) 2, scalar (.addi 7 0 0) 2,
      scalar (.addi 28 0 0) 2, scalar (.addi 29 0 0) 2,
      scalar (.addi 30 0 0) 2, scalar (.addi 9 0 0) 2] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem load_effect (s : CPU) : LoadedInputs s (execute loadInputs s) := by
  constructor <;>
    simp (config := {decide := true}) [load_shape, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, inputWords, loadWords,
      shiftedWords, accumulatorWords, pack] <;>
    bv_kernel

structure EntryFrame (s out : CPU) : Prop where
  memory : out.mem = savedMemory s
  pc : out.pc = s.pc + 58#64
  output : out.reg 10 = s.reg 10
  right : out.reg 12 = s.reg 12
  link : out.reg 1 = s.reg 1
  stack : out.reg 2 = savedStack s
  table : out.reg 23 = s.pc + BitVec.ofNat 64 riscvModulusOffset
  left : inputWords out = loadWords (savedMemory s) (s.reg 11)
  clear : pack (shiftedWords out) = 0

theorem entry_effect (s : CPU) : EntryFrame s (execute entry s) := by
  let saved := execute stackSaves s
  obtain ⟨memory, pc, stack, kept⟩ := stack_effect s
  have loaded := load_effect saved
  rw [entry_shape, execute_append]
  refine ⟨loaded.memory.trans memory, ?_, loaded.output.trans (kept 10 (by decide)),
    loaded.right.trans (kept 12 (by decide)), loaded.link.trans (kept 1 (by decide)),
    loaded.stack.trans stack, ?_, ?_, loaded.clear⟩
  · rw [loaded.pc, pc, BitVec.add_assoc]
    rfl
  · rw [loaded.table, pc, BitVec.add_assoc]
    rfl
  · rw [loaded.left, memory, kept 11 (by decide)]

end Crypto.BlsFpMul.RISCV64
