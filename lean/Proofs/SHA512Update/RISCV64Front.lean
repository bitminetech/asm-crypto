import Proofs.SHA512Blocks.RISCV64SeedUpdate

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Branch Instruction Width)
open Crypto.RISCV64.SailPort (validPoly)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar seedUpdateInitial seedUpdateInput seedCopyGuardImage seedCopyMoveImage)
open Crypto.SHA512Blocks.RISCV64.Caller (updateDescriptorCode updateDescriptorImage updateDescriptorChecked updateDescriptorBound)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def oldCount (s : CPU) := s.mem.read64 (s.reg 10#5 + 64#64)
def messageCount (s : CPU) := s.mem.read64 (s.reg 11#5 + 16#64)
def fill (s : CPU) := oldCount s &&& 127#64

structure FrontResult (s out : CPU) : Prop where
  remaining : out.reg 18#5 = messageCount s
  context : out.reg 8#5 = s.reg 10#5
  source : out.reg 9#5 = seedUpdateInput s
  filled : out.reg 19#5 = fill s
  stack : out.reg 2#5 = s.reg 2#5
  cursor : out.pc = s.pc + (if fill s = 0#64 then 110#64 else 32#64)
  memory : out.mem = s.mem.write64 (s.reg 10#5 + 64#64) (oldCount s + messageCount s)

theorem front_effect (s : CPU) : FrontResult s (execute updateDescriptorCode s) := by
  by_cases nonempty : s.mem.read64 (s.regs[10] + 64#64) &&& 127#64 = 0#64 <;>
    constructor <;>
    simp (config := {decide := true}) [updateDescriptorCode, seedUpdateInitial, seedUpdateInput,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Branch.taken, CPU.put, CPU.advance, CPU.write, CPU.reg,
      Width.load, Width.store, oldCount, messageCount, fill, nonempty, BitVec.add_assoc]

def refillCompare : List Op :=
  [scalar (.addi 6 0 128#64) 4, .core (.core (.sub 6 6 19)), scalar (.branch .geu 18 6 6#64) 4]

def refillSelect : List Op := [scalar (.add 6 0 18) 2]

def refillArgs : List Op :=
  [scalar (.addi 7 8 72#64) 4, scalar (.add 7 7 19) 2,
    scalar (.add 19 19 6) 2, .core (.core (.sub 18 18 6))]

def refillCompareImage := (update.drop 23).take 3
def refillSelectImage := (update.drop 26).take 1
def refillArgsImage := (update.drop 27).take 4

theorem refill_checked :
    (checkFragment refillCompareImage 0 refillCompare = true ∧
      (refillCompareImage.all fun bytes => (decodeChunk bytes).any validPoly) = true) ∧
    (checkFragment refillSelectImage 0 refillSelect = true ∧
      (refillSelectImage.all fun bytes => (decodeChunk bytes).any validPoly) = true) ∧
    (checkFragment refillArgsImage 0 refillArgs = true ∧
      (refillArgsImage.all fun bytes => (decodeChunk bytes).any validPoly) = true) ∧
    (update.drop 31).take 1 = seedCopyGuardImage ∧ (update.drop 32).take 6 = seedCopyMoveImage := by
  decide +kernel

def room (s : CPU) := 128#64 - s.reg 19#5

def refillAmount (s : CPU) := if (s.reg 18#5).toNat < (room s).toNat then s.reg 18#5 else room s

def refillSelected (s : CPU) :=
  let checked := execute refillCompare s
  if (s.reg 18#5).toNat < (room s).toNat then execute refillSelect checked else checked

theorem refill_selected (s : CPU) :
    refillSelected s = (s.advance 14).put 6#5 (refillAmount s) := by
  by_cases smaller : s.regs[18].toNat < (128#64 - s.regs[19]).toNat <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at smaller <;>
    simp (config := {decide := true}) [refillSelected, refillAmount, room, refillCompare, refillSelect,
      execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, Branch.taken, CPU.put, CPU.advance, CPU.reg, BitVec.ult, BitVec.toNat_sub, smaller, Nat.not_le.mpr, Nat.le_of_not_gt,
      BitVec.add_assoc]

theorem refill_args_effect (s : CPU) :
    let out := execute refillArgs (refillSelected s)
    out.reg 6#5 = refillAmount s ∧ out.reg 7#5 = s.reg 8#5 + 72#64 + s.reg 19#5 ∧
      out.reg 19#5 = s.reg 19#5 + refillAmount s ∧
      out.reg 18#5 = s.reg 18#5 - refillAmount s ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 26#64 ∧ out.mem = s.mem := by
  rw [show execute refillArgs (refillSelected s) = execute refillArgs ((s.advance 14).put 6#5 (refillAmount s))
      from congrArg (execute refillArgs) (refill_selected s)]
  simp (config := {decide := true}) [refillArgs, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.advance, CPU.reg, BitVec.add_assoc]

end Crypto.SHA512Update.RISCV64
