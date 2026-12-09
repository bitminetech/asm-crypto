import Proofs.BlsFpMul.RISCVStandardCode
import Proofs.KzgFrMul.RISCVABI

namespace Crypto.BlsFpMul.RISCV64.StandardCall

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.RISCV64 (stackSaves savedMemory savedStack stack_effect)
open Crypto.BlsFpMul.RISCV64

structure Loaded (s out : CPU) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 46#64
  output : out.reg 10 = s.reg 12
  right : out.reg 12 = s.reg 11
  link : out.reg 1 = s.reg 1
  stack : out.reg 2 = s.reg 2
  table : out.reg 23 = s.pc + 2460#64
  left : inputWords out = loadWords s.mem (s.reg 10)
  clear : pack (shiftedWords out) = 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem load_effect (s : CPU) : Loaded s (execute (moves ++ load) s) := by
  have zero : s.reg 0#5 = 0#64 := rfl
  constructor <;>
    simp (config := {decide := true}) [moves, load, accumulatorLanes, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, inputWords, loadWords,
      shiftedWords, accumulatorWords, pack, zero] <;>
    bv_kernel

attribute [local irreducible] execute

structure EntryFrame (s out : CPU) : Prop where
  memory : out.mem = savedMemory s
  pc : out.pc = s.pc + 66#64
  output : out.reg 10 = s.reg 12
  right : out.reg 12 = s.reg 11
  link : out.reg 1 = s.reg 1
  stack : out.reg 2 = savedStack s
  table : out.reg 23 = s.pc + BitVec.ofNat 64 Standard.riscvModulusOffset
  left : inputWords out = loadWords (savedMemory s) (s.reg 10)
  clear : pack (shiftedWords out) = 0

set_option maxHeartbeats 4000000 in
theorem entry_effect (s : CPU) : EntryFrame s (execute stagedEntry s) := by
  let saved := execute stackSaves s
  obtain ⟨memory, pc, stack, kept⟩ := stack_effect s
  have loaded := load_effect saved
  rw [stagedEntry, execute_append]
  refine ⟨loaded.memory.trans memory, ?_, loaded.output.trans (kept 12 (by decide)),
    loaded.right.trans (kept 11 (by decide)), loaded.link.trans (kept 1 (by decide)),
    loaded.stack.trans stack, ?_, ?_, loaded.clear⟩
  · rw [loaded.pc, pc, BitVec.add_assoc]; rfl
  · rw [loaded.table, pc, BitVec.add_assoc]; rfl
  · rw [loaded.left, memory, kept 10 (by decide)]

end Crypto.BlsFpMul.RISCV64.StandardCall
