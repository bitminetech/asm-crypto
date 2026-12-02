import Proofs.AES128CTR.RISCV64Code
import Proofs.AES128CTR.Counter

namespace Crypto.AES128CTR.RISCV64

open Crypto.Reference (CTRIncrement)
open Crypto.RISCV64 (CPU)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def counterRegisters (s : CPU) : CounterWords := ⟨s.reg 22#5, s.reg 23#5⟩

def incrementCode : CTRIncrement → List (Nat × Op)
  | .full => [(0x148, scalar (.addi 23#5 23#5 1#64) 2),
      (0x14a, .setIfZero 6#5 23#5), (0x14e, scalar (.add 22#5 22#5 6#5) 2)]
  | .low32 => [(0x152, .core (.core (.addImmediateWord 6#5 23#5 1#32 4))),
      (0x156, scalar (.slli 6#5 6#5 32#6) 2), (0x158, scalar (.srli 6#5 6#5 32#6) 4),
      (0x15c, scalar (.srli 7#5 23#5 32#6) 4), (0x160, scalar (.slli 7#5 7#5 32#6) 2),
      (0x162, scalar (.or 23#5 7#5 6#5) 4)]

private def ctrXorDecoded :=
  decodeSequence decodeChunk Op.width (byteLength ctrXorInstructions) 0 ctrXorInstructions

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem increment_bound (mode : CTRIncrement) :
    (incrementCode mode).all (fun (offset, op) => decide (instructionAt ctrXorDecoded offset = some op)) = true := by
  cases mode <;> decide +kernel

def runIncrement (mode : CTRIncrement) (s : CPU) : CPU :=
  (incrementCode mode).foldl (fun before (_, op) => op.step before) s

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem increment_effect (s : CPU) (mode : CTRIncrement) :
    let out := runIncrement mode s
    counterRegisters out = (counterRegisters s).advance mode ∧ out.mem = s.mem ∧
      out.pc = s.pc + (if mode = .full then 8#64 else 20#64) := by
  cases mode <;>
    simp (config := {decide := true}) [counterRegisters, CounterWords.advance, runIncrement,
      incrementCode, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  generalize s.reg 23#5 = low
  change (low >>> (32 : Nat) <<< (32 : Nat)) |||
      ((((low.setWidth 32) + 1#32).signExtend 64) <<< (32 : Nat) >>> (32 : Nat)) =
      low.extractLsb' 32 32 ++ (low.extractLsb' 0 32 + 1#32)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lower : (low.setWidth 32) + 1#32 = low.extractLsb' 0 32 + 1#32 := rfl
  rw [lower]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have drop : 32 + i - 32 = i := by omega
  have range : ¬32 + i < 32 := by omega
  by_cases bottom : i < 32
  · have next : 32 + i < 64 := by omega
    simp [hi, bottom, next, range, drop]
  · have next : ¬32 + i < 64 := by omega
    have next' : ¬i + 32 < 64 := by omega
    have inside : i - 32 < 32 := by omega
    have order : 32 + (i - 32) = i := by omega
    have order' : (i - 32) + 32 = i := by omega
    simp [hi, bottom, next, next', inside, order, order']

end Crypto.AES128CTR.RISCV64
