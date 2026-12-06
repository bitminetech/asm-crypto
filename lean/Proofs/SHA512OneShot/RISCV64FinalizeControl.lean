import Reference.SHA512Digest
import Proofs.SHA512Block.RISCV64SeedFinalPrefix
import Proofs.SHA512Block.RISCV64SeedFinalImages

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)
open Crypto.SHA512Block.RISCV64

structure PaddingPrefix (s out : CPU) (count : BitVec 64) : Prop where
  cursor : out.pc = s.pc + 34#64
  index : out.reg 5#5 = (count &&& 127#64) + 1#64
  limit : out.reg 28#5 = 128#64
  context : out.reg 8#5 = s.reg 10#5
  output : out.reg 9#5 = s.reg 11#5
  buffer : out.reg 18#5 = seedBuffer s
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem.write8 (seedBuffer s + (count &&& 127#64)) 128#8

set_option maxRecDepth 8192 in
theorem paddingPrefix_effect (s : CPU) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 10#5 + 64#64) = count) :
    PaddingPrefix s (execute seedFinalPrefix s) count := by
  have raw : s.mem.read64 (s.regs[10] + 64#64) = count := by simpa [CPU.reg] using value
  constructor <;>
    simp (config := {decide := true}) [seedFinalPrefix, seedBuffer, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, CPU.reg, CPU.advance, CPU.write,
      Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, raw, BitVec.add_assoc]

structure PaddingDecision (s out : CPU) (count : BitVec 64) : Prop where
  cursor : out.pc = s.pc + (if (count &&& 127#64) < 112#64 then 46#64 else 16#64)
  memory : out.mem = s.mem
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

theorem paddingDecision_effect (s : CPU) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 8#5 + 64#64) = count) :
    PaddingDecision s (execute seedFinalChooseBlock s) count := by
  have raw : s.mem.read64 (s.regs[8] + 64#64) = count := by simpa [CPU.reg] using value
  by_cases short : count.toNat &&& 127 < 112 <;> constructor <;>
    simp (config := {decide := true}) [seedFinalChooseBlock, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
      CPU.put, CPU.reg, CPU.advance, Crypto.RISCV64.Width.load, raw, BitVec.ult, BitVec.lt_def, short, BitVec.add_assoc]

def extraBlockCallImage := (final.drop 33).take 4

def extraBlockCall : List Op :=
  [scalar (.add 10 0 8) 2, scalar (.add 11 0 18) 2, scalar (.addi 12 0 1#64) 2,
    .core (.core (.jal 1#5 220#64))]

theorem extraBlockCall_decoded :
    extraBlockCallImage.mapM decodeChunk = some extraBlockCall := by decide +kernel

structure ExtraBlockCall (s out : CPU) : Prop where
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  hash : out.reg 10#5 = s.reg 8#5
  input : out.reg 11#5 = s.reg 18#5
  one : out.reg 12#5 = 1#64
  stack : out.reg 2#5 = s.reg 2#5
  cursor : out.pc = s.pc + 226#64
  link : out.reg 1#5 = s.pc + 10#64
  memory : out.mem = s.mem

theorem extraBlockCall_effect (s : CPU) : ExtraBlockCall s (execute extraBlockCall s) := by
  constructor <;> simp (config := {decide := true}) [extraBlockCall, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.put, CPU.advance, CPU.reg, BitVec.add_assoc]

structure LengthSetup (s out : CPU) (count : BitVec 64) : Prop where
  cursor : out.pc = s.pc + 16#64
  memory : out.mem = s.mem
  upper : out.reg 6#5 = count >>> 61
  lower : out.reg 5#5 = count <<< 3
  index : out.reg 7#5 = 7#64
  pointer : out.reg 28#5 = s.reg 18#5 + 112#64
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

theorem lengthSetup_effect (s : CPU) (count : BitVec 64)
    (value : s.mem.read64 (s.reg 8#5 + 64#64) = count) :
    LengthSetup s (execute lengthSetupCore s) count := by
  have shape : lengthSetupCore =
      [scalar (.load .double 5 8 64#64) 4, scalar (.srli 6 5 61#6) 4,
        scalar (.slli 5 5 3#6) 2, scalar (.addi 7 0 7#64) 2,
        scalar (.addi 28 18 112#64) 4] := by decide +kernel
  rw [shape]
  have raw : s.mem.read64 (s.regs[8] + 64#64) = count := by simpa [CPU.reg] using value
  constructor <;>
    simp (config := {decide := true}) [execute,
      Crypto.AES128CTR.RISCV64.Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, CPU.reg, CPU.advance, Crypto.RISCV64.Width.load, raw, BitVec.add_assoc]

end Crypto.SHA512OneShot.RISCV64
