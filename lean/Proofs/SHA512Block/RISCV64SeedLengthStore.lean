import Proofs.SHA512Block.RISCV64SeedFinalPrefix
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction)
open Crypto.SHA512SeedImage.RISCV64 (final)

abbrev LengthOp := Crypto.AES128CTR.RISCV64.Op

private def lengthCore (op : Crypto.RISCV64.Op) (width : Nat) : LengthOp := .core (scalar op width)
def lengthRun (code : List LengthOp) (s : CPU) : CPU := code.foldl (fun before op => op.step before) s

def lengthSetup : List LengthOp :=
  [lengthCore (.load .double 5 8 64#64) 4, lengthCore (.srli 6 5 61#6) 4,
    lengthCore (.slli 5 5 3#6) 2, lengthCore (.addi 7 0 7#64) 2,
    lengthCore (.addi 28 18 112#64) 4]

def lengthStore : List LengthOp :=
  [lengthCore (.store .byte 6 28 0#64) 4, lengthCore (.srli 6 6 8#6) 4,
    lengthCore (.store .byte 5 28 8#64) 4, lengthCore (.srli 5 5 8#6) 4,
    lengthCore (.addi 28 28 1#64) 2, lengthCore (.addi 7 7 (-1#64)) 2,
    .branchNonnegative 7#5 (-20#64)]

def lengthSetupImage := (final.drop 43).take 5
def lengthStoreImage := (final.drop 48).take 7

theorem lengthStore_decodes :
    lengthSetupImage.mapM Crypto.AES128CTR.RISCV64.decodeChunk = some lengthSetup ∧
      lengthStoreImage.mapM Crypto.AES128CTR.RISCV64.decodeChunk = some lengthStore := by decide +kernel

structure LengthSetupView (s out : CPU) : Prop where
  pc : out.pc = s.pc + 16#64
  memory : out.mem = s.mem
  upper : out.reg 6#5 = 0#64
  lower : out.reg 5#5 = 256#64
  index : out.reg 7#5 = 7#64
  pointer : out.reg 28#5 = s.reg 18#5 + 112#64
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

theorem lengthSetup_effect (s : CPU) (seedLength : s.mem.read64 (s.reg 8#5 + 64#64) = 32#64) :
    LengthSetupView s (lengthRun lengthSetup s) := by
  have raw : s.mem.read64 (s.regs[8] + 64#64) = 32#64 := by simpa [CPU.reg] using seedLength
  constructor <;>
    simp (config := {decide := true}) [lengthSetup, lengthRun, lengthCore,
      Crypto.AES128CTR.RISCV64.Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.put, CPU.reg, CPU.advance, Crypto.RISCV64.Width.load, raw, BitVec.add_assoc]

def storeLengthOctets (m : Arm64.Memory) (address : Addr) (lo hi : BitVec 8) : Arm64.Memory :=
  (m.write8 address hi).write8 (address + 8#64) lo

structure LengthStoreView (s out : CPU) : Prop where
  pc : out.pc = s.pc + (if 0 ≤ (s.reg 7#5 - 1#64).toInt then 0#64 else 24#64)
  memory : out.mem = storeLengthOctets s.mem (s.reg 28#5)
    ((s.reg 5#5).setWidth 8) ((s.reg 6#5).setWidth 8)
  upper : out.reg 6#5 = s.reg 6#5 >>> 8
  lower : out.reg 5#5 = s.reg 5#5 >>> 8
  index : out.reg 7#5 = s.reg 7#5 - 1#64
  pointer : out.reg 28#5 = s.reg 28#5 + 1#64
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

private def storedLength (s : CPU) : CPU :=
  let out := s.write (storeLengthOctets s.mem (s.reg 28#5)
    ((s.reg 5#5).setWidth 8) ((s.reg 6#5).setWidth 8))
  ((((out.advance 20).put 6#5 (s.reg 6#5 >>> 8)).put 5#5 (s.reg 5#5 >>> 8)).put
    28#5 (s.reg 28#5 + 1#64)).put 7#5 (s.reg 7#5 - 1#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lengthStore_effect (s : CPU) : LengthStoreView s (lengthRun lengthStore s) := by
  let beforeBranch := lengthRun (lengthStore.take 6) s
  have prep : beforeBranch = storedLength s := by
    simp (config := {decide := true}) [beforeBranch, storedLength, lengthRun, lengthStore, lengthCore,
      Crypto.AES128CTR.RISCV64.Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.Width.store, storeLengthOctets, CPU.advance, CPU.put, CPU.write, CPU.reg,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have shape : lengthRun lengthStore s = (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64)).step
      beforeBranch := rfl
  have idx : (storedLength s).reg 7#5 = s.reg 7#5 - 1#64 := by simp [storedLength]
  rw [shape, prep]
  simp only [Crypto.AES128CTR.RISCV64.Op.step, idx]
  by_cases more : 0 ≤ (s.reg 7#5 - 1#64).toInt
  · rw [if_pos more]
    have atHead : (storedLength s).pc + (-20#64) = s.pc := by
      simp only [storedLength, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance,
        BitVec.add_assoc, show BitVec.ofNat 64 20 + (-20#64) = 0#64 from rfl, BitVec.add_zero]
    rw [atHead]
    let out := storedLength s
    have changed : ({out with pc := s.pc} : CPU).regs = out.regs := rfl
    have kept (r : Reg) : ({out with pc := s.pc} : CPU).reg r = out.reg r := by
      unfold CPU.reg
      rw [changed]
    refine ⟨by rw [if_pos more, BitVec.add_zero], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (kept 6#5).trans (by simp (config := {decide := true}) [out, storedLength])
    · exact (kept 5#5).trans (by simp (config := {decide := true}) [out, storedLength])
    · exact (kept 7#5).trans idx
    · exact (kept 28#5).trans (by simp (config := {decide := true}) [out, storedLength])
    · exact (kept 8#5).trans (by simp (config := {decide := true}) [out, storedLength])
    · exact (kept 9#5).trans (by simp (config := {decide := true}) [out, storedLength])
    · exact (kept 18#5).trans (by simp (config := {decide := true}) [out, storedLength])
    · exact (kept 2#5).trans (by simp (config := {decide := true}) [out, storedLength])
  · rw [if_neg more]
    constructor <;> simp (config := {decide := true}) only [
      storedLength, if_true, if_false, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance,
      Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write, Crypto.RISCV64.memory_advance,
      more, if_neg, BitVec.add_assoc, show 20#64 + BitVec.ofNat 64 4 = 24#64 from rfl]

end Crypto.SHA512Block.RISCV64
