import Proofs.SHA512Block.RISCV64SeedZeroPad

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)

def seedFinalPrefix : List Op :=
  [scalar (.add 8 0 10) 2, scalar (.add 9 0 11) 2, scalar (.addi 18 8 72#64) 4,
    scalar (.load .double 5 8 64#64) 4, scalar (.andi 5 5 127#64) 4, scalar (.add 6 18 5) 4,
    scalar (.addi 7 0 128#64) 4, scalar (.store .byte 7 6 0#64) 4, scalar (.addi 5 5 1#64) 2,
    scalar (.addi 28 0 128#64) 4]

def seedFinalChooseBlock : List Op :=
  [scalar (.load .double 5 8 64#64) 4, scalar (.andi 5 5 127#64) 4,
    scalar (.addi 6 0 112#64) 4, scalar (.branch .ltu 5 6 34#64) 4]

def seedFinalChooseBlockAt (delta : Addr) : List Op :=
  seedFinalChooseBlock.take 3 ++ [scalar (.branch .ltu 5 6 delta) 4]

def seedFinalPrefixImage := (final.drop 14).take 10
def seedFinalChooseBlockImage := (final.drop 29).take 4

theorem seedFinalPrefix_decodes :
    seedFinalPrefixImage.mapM decodeChunk = some seedFinalPrefix ∧
      seedFinalChooseBlockImage.mapM decodeChunk = some seedFinalChooseBlock := by decide +kernel

def seedBuffer (s : CPU) := s.reg 10#5 + 72#64

structure SeedFinalPrefixView (s out : CPU) : Prop where
  pc : out.pc = s.pc + 34#64
  index : out.reg 5#5 = 33#64
  limit : out.reg 28#5 = 128#64
  context : out.reg 8#5 = s.reg 10#5
  output : out.reg 9#5 = s.reg 11#5
  buffer : out.reg 18#5 = seedBuffer s
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem.write8 (seedBuffer s + 32#64) 128#8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem seedFinalPrefix_effect (s : CPU) (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) :
    SeedFinalPrefixView s (execute seedFinalPrefix s) := by
  have countRaw : s.mem.read64 (s.regs[10] + 64#64) = 32#64 := by simpa [CPU.reg] using count
  constructor <;>
    simp (config := {decide := true}) [seedFinalPrefix, seedBuffer, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, CPU.reg, CPU.advance, CPU.write,
      Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, countRaw, BitVec.add_assoc]

theorem seedPadGuard_done (s : CPU) (index : s.reg 5#5 = 128#64) (stop : s.reg 28#5 = 128#64) :
    seedPadGuard.step s = s.advance 16 := by
  simp [seedPadGuard, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, index, stop, CPU.advance]

theorem seedFinalChooseBlock_effect_at (s : CPU) (count : s.mem.read64 (s.reg 8#5 + 64#64) = 32#64)
    (delta : Addr) :
    let out := execute (seedFinalChooseBlockAt delta) s
    out.pc = s.pc + (12#64 + delta) ∧ out.mem = s.mem ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have countRaw : s.mem.read64 (s.regs[8] + 64#64) = 32#64 := by simpa [CPU.reg] using count
  simp (config := {decide := true}) [seedFinalChooseBlockAt, seedFinalChooseBlock, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
    CPU.put, CPU.reg, CPU.advance, Crypto.RISCV64.Width.load, countRaw, BitVec.add_assoc]

theorem seedFinalChooseBlock_effect (s : CPU) (count : s.mem.read64 (s.reg 8#5 + 64#64) = 32#64) :
    let out := execute seedFinalChooseBlock s
    out.pc = s.pc + 46#64 ∧ out.mem = s.mem ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 18#5 ∧ out.reg 2#5 = s.reg 2#5 :=
  seedFinalChooseBlock_effect_at s count 34#64

end Crypto.SHA512Block.RISCV64
