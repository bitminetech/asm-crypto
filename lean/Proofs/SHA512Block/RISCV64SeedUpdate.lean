import Proofs.SHA512Block.RISCV64SeedCopy

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (update)

def seedUpdateInitial : List Op :=
  [scalar (.add 8 0 10) 2,
    scalar (.load .double 5 11 8#64) 4,
    scalar (.load .double 18 11 16#64) 4,
    scalar (.add 9 11 5) 4,
    scalar (.load .double 5 8 64#64) 4,
    scalar (.andi 19 5 127#64) 4,
    scalar (.add 5 5 18) 2,
    scalar (.store .double 5 8 64#64) 4,
    scalar (.branch .eq 19 0 70#64) 4]

def seedUpdateCheckBlocks : List Op :=
  [scalar (.srli 12 18 7#6) 4, scalar (.branch .eq 12 0 16#64) 2]

def seedUpdateCopySetup : List Op :=
  [scalar (.andi 6 18 127#64) 4, scalar (.addi 7 8 72#64) 4]

def seedUpdateBeforeBlocks (s : CPU) := execute seedUpdateInitial s
def seedUpdateBeforeCopySetup (s : CPU) := execute seedUpdateCheckBlocks (seedUpdateBeforeBlocks s)
def seedUpdateBeforeCopy (s : CPU) := execute seedUpdateCopySetup (seedUpdateBeforeCopySetup s)

def seedUpdateInitialImage := (update.drop 14).take 9
def seedUpdateCheckBlocksImage := (update.drop 44).take 2
def seedUpdateCopySetupImage := (update.drop 51).take 2

theorem seedUpdatePrefix_decodes :
    seedUpdateInitialImage.mapM decodeChunk = some seedUpdateInitial ∧
      seedUpdateCheckBlocksImage.mapM decodeChunk = some seedUpdateCheckBlocks ∧
      seedUpdateCopySetupImage.mapM decodeChunk = some seedUpdateCopySetup := by decide +kernel

def seedUpdateInput (s : CPU) : Addr := s.reg 11#5 + s.mem.read64 (s.reg 11#5 + 8#64)

structure SeedUpdatePrefixView (s out : CPU) : Prop where
  pc : out.pc = s.pc + 126#64
  src : out.reg 9#5 = seedUpdateInput s
  dst : out.reg 7#5 = s.reg 10#5 + 72#64
  count : out.reg 6#5 = 32#64
  context : out.reg 8#5 = s.reg 10#5
  stack : out.reg 2#5 = s.reg 2#5
  updated : out.mem = s.mem.write64 (s.reg 10#5 + 64#64) 32#64

theorem initial_view (s : CPU)
    (empty : s.mem.read64 (s.reg 10#5 + 64#64) = 0#64)
    (size : s.mem.read64 (s.reg 11#5 + 16#64) = 32#64) :
    let out := seedUpdateBeforeBlocks s
    out.reg 18#5 = 32#64 ∧ out.reg 8#5 = s.reg 10#5 ∧ out.reg 9#5 = seedUpdateInput s ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 98#64 ∧
      out.mem = s.mem.write64 (s.reg 10#5 + 64#64) 32#64 := by
  have lengthRaw : s.mem.read64 (s.regs[11] + 16#64) = 32#64 := by simpa [CPU.reg] using size
  have emptyRaw : s.mem.read64 (s.regs[10] + 64#64) = 0#64 := by simpa [CPU.reg] using empty
  simp (config := {decide := true}) [seedUpdateBeforeBlocks, seedUpdateInitial, seedUpdateInput,
    execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Branch.taken, CPU.put, CPU.advance, CPU.write, CPU.reg,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, lengthRaw, emptyRaw, BitVec.add_assoc]

theorem noBlock_view (s : CPU) (size : s.reg 18#5 = 32#64) :
    let out := execute seedUpdateCheckBlocks s
    out.reg 18#5 = s.reg 18#5 ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.pc = s.pc + 20#64 ∧ out.mem = s.mem := by
  have lengthRaw : s.regs[18] = 32#64 := by simpa [CPU.reg] using size
  simp (config := {decide := true}) [seedUpdateCheckBlocks, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Branch.taken, CPU.put, CPU.advance, CPU.reg, lengthRaw, BitVec.add_assoc, size]

private theorem copySetup_view (s : CPU) (size : s.reg 18#5 = 32#64) :
    let out := execute seedUpdateCopySetup s
    out.reg 6#5 = 32#64 ∧ out.reg 7#5 = s.reg 8#5 + 72#64 ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.pc = s.pc + 8#64 ∧ out.mem = s.mem := by
  have lengthRaw : s.regs[18] = 32#64 := by simpa [CPU.reg] using size
  simp (config := {decide := true}) [seedUpdateCopySetup, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.put, CPU.advance, CPU.reg, lengthRaw, BitVec.add_assoc]

theorem seedUpdateBeforeCopy_result (s : CPU)
    (empty : s.mem.read64 (s.reg 10#5 + 64#64) = 0#64)
    (size : s.mem.read64 (s.reg 11#5 + 16#64) = 32#64) :
    SeedUpdatePrefixView s (seedUpdateBeforeCopy s) := by
  let first := seedUpdateBeforeBlocks s
  let second := seedUpdateBeforeCopySetup s
  have initial := initial_view s empty size
  have noBlock := noBlock_view first initial.1
  have setup := copySetup_view second (noBlock.1.trans initial.1)
  refine ⟨?_, setup.2.2.2.1.trans (noBlock.2.2.1.trans initial.2.2.1), ?_, setup.1,
    setup.2.2.1.trans (noBlock.2.1.trans initial.2.1),
    setup.2.2.2.2.1.trans (noBlock.2.2.2.1.trans initial.2.2.2.1),
    setup.2.2.2.2.2.2.trans (noBlock.2.2.2.2.2.trans initial.2.2.2.2.2)⟩
  · have firstPC : first.pc = s.pc + 98#64 := initial.2.2.2.2.1
    have secondPC : second.pc = first.pc + 20#64 := noBlock.2.2.2.2.1
    have thirdPC : (seedUpdateBeforeCopy s).pc = second.pc + 8#64 := setup.2.2.2.2.2.1
    rw [thirdPC, secondPC, firstPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · have context : second.reg 8#5 = s.reg 10#5 := noBlock.2.1.trans initial.2.1
    exact setup.2.1.trans (congrArg (· + 72#64) context)

end Crypto.SHA512Block.RISCV64
