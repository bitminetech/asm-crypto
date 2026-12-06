import Proofs.SHA512Block.RISCV64BlockBoundaries
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk execute_append)
open Crypto.SHA512SeedImage.RISCV64 (final)

def digestBytePrefix : List Op :=
  [scalar (.store .byte 7 28 0#64) 4, scalar (.srli 7 7 8#6) 4,
    scalar (.addi 28 28 (-1#64)) 2]

def digestByteTail : List Op := countdownCode 29#5 (-12#64)
def digestByte := digestBytePrefix ++ digestByteTail

def digestByteImage := (final.drop 82).take 5

theorem digestByte_decodes : digestByteImage.mapM decodeChunk = some digestByte := by decide +kernel

private def digestByteWrite (s : CPU) : CPU :=
  let stored := (s.advance 10).write (s.mem.write8 (s.reg 28#5) ((s.reg 7#5).setWidth 8))
  (stored.put 7#5 (s.reg 7#5 >>> 8)).put 28#5 (s.reg 28#5 - 1#64)

private theorem prefix_shape (s : CPU) : execute digestBytePrefix s = digestByteWrite s := by
  simp (config := {decide := true}) [digestBytePrefix, digestByteWrite, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.store, CPU.advance, CPU.put, CPU.write, CPU.reg, BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

structure DigestByteEffect (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = s.mem.write8 (s.reg 28#5) ((s.reg 7#5).setWidth 8)
  word : out.reg 7#5 = s.reg 7#5 >>> 8
  cursor : out.reg 28#5 = s.reg 28#5 - 1#64
  count : out.reg 29#5 = BitVec.ofNat 64 n
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  outerIndex : out.reg 5#5 = s.reg 5#5
  pc : out.pc = s.pc + (if n = 0 then 16#64 else 0#64)

set_option maxRecDepth 8192 in
theorem digestByte_effect (s : CPU) (n : Nat) (bound : n < 8)
    (counter : s.reg 29#5 = BitVec.ofNat 64 (n + 1)) :
    DigestByteEffect s (execute digestByte s) n := by
  let written := digestByteWrite s
  have writtenCount : written.reg 29#5 = BitVec.ofNat 64 (n + 1) := by
    simp (config := {decide := true}) [written, digestByteWrite, counter]
  have after := countdown_view written 29#5 (-12#64) (by decide) n (by omega) writtenCount
  unfold digestByte digestByteTail
  rw [execute_append, prefix_shape]
  change DigestByteEffect s (execute (countdownCode 29#5 (-12#64)) written) n
  refine ⟨after.1, ?_, ?_, after.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after.2.1 7#5 (by decide)]
    simp (config := {decide := true}) [written, digestByteWrite]
  · rw [after.2.1 28#5 (by decide)]
    simp (config := {decide := true}) [written, digestByteWrite]
  · rw [after.2.1 8#5 (by decide)]
    simp (config := {decide := true}) [written, digestByteWrite]
  · rw [after.2.1 9#5 (by decide)]
    simp (config := {decide := true}) [written, digestByteWrite]
  · rw [after.2.1 2#5 (by decide)]
    simp (config := {decide := true}) [written, digestByteWrite]
  · rw [after.2.1 5#5 (by decide)]
    simp (config := {decide := true}) [written, digestByteWrite]
  · rw [after.2.2.2, show written.pc = s.pc + 10#64 from rfl, BitVec.add_assoc]
    split <;> rfl

end Crypto.SHA512Block.RISCV64
