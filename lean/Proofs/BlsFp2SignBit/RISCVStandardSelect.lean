import Proofs.BlsFp2SignBit.RISCVStandardFold
import Proofs.BlsFpMul.RISCVExit

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure Prepared (s t : CPU) : Prop where
  count : t.reg 7#5 = 6#64
  accumulator : t.reg 5#5 = 0#64
  cursor : t.reg 29#5 = s.reg 18#5 + 48#64
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 8#64

set_option maxRecDepth 10000 in
theorem prepare_effect (s : CPU) : Prepared s (execute prepareFold s) := by
  constructor <;>
    simp (config := {decide := true}) [prepareFold, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, BitVec.add_assoc]

theorem reduce_six (m : Crypto.RISCV64.Memory) (p : Addr) :
    reduceWords m p 0#64 6 = (readLimbs m p).orReduce := by
  simp [reduceWords, readLimbs, Words.orReduce, BitVec.add_assoc, BitVec.or_assoc]

def reduced (s : CPU) : CPU := execute (prepareFold ++ foldCode 6) s

structure ReduceFacts (s : CPU) : Prop where
  aggregate : (reduced s).reg 5#5 = (readLimbs s.mem (s.reg 18#5 + 48#64)).orReduce
  stack : (reduced s).reg 2#5 = s.reg 2#5
  output : (reduced s).reg 9#5 = s.reg 9#5
  memory : (reduced s).mem = s.mem
  pc : (reduced s).pc = s.pc + 24#64

theorem reduce_effect (s : CPU) : ReduceFacts s := by
  have ready := prepare_effect s
  have loop := fold_effect (execute prepareFold s) 6 (by decide) ready.count
  have run : reduced s = execute (foldCode 6) (execute prepareFold s) := execute_append _ _ _
  constructor
  · rw [run, loop.aggregate, ready.memory, ready.cursor, ready.accumulator, reduce_six]
  · rw [run, loop.stack, ready.stack]
  · rw [run, loop.output, ready.output]
  · rw [run, loop.memory, ready.memory]
  · rw [run, loop.pc, if_neg (by decide : 6 ≠ 0), ready.pc, BitVec.add_assoc]
    rfl

private def mask (w : Addr) : Addr := (if 0#64 < w then 1#64 else 0#64) + (-1#64)

private theorem mask_zero (w : Addr) : mask w = if w = 0#64 then -1#64 else 0#64 := by
  by_cases zero : w = 0#64
  · subst w
    rfl
  · have pos : 0#64 < w := by
      change 0 < w.toNat
      have value : w.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
      omega
    simp [mask, zero, pos]

structure EmitFacts (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 9#5)
    (if s.reg 5#5 = 0#64 then s.mem.read64 (s.reg 2#5) else s.mem.read64 (s.reg 2#5 + 8#64))
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.pc + 26#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem emit_effect (s : CPU) : EmitFacts s (execute selectSign s) := by
  have zeroSelect (a b w : Addr) : b ^^^ ((a ^^^ b) &&& mask w) = if w = 0#64 then a else b := by
    rw [mask_zero]
    by_cases zero : w = 0#64
    · simp only [if_pos zero]
      rw [xor_select _ _ _ (.inr rfl), if_neg (by decide : (-1#64 : Addr) ≠ 0#64)]
    · simp only [if_neg zero]
      rw [xor_select _ _ _ (.inl rfl), if_pos rfl]
  have zeroReg : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;>
    simp (config := {decide := true}) [selectSign, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
      Crypto.RISCV64.reg_put, BitVec.add_assoc, zeroReg]
  have machineMask (w : Addr) :
      (if 0 < w.toNat then 1#64 else 0#64) + 18446744073709551615#64 = mask w := rfl
  rw [machineMask, zeroSelect]

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
