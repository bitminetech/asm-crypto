import Proofs.SHA512Update.RISCV64UnalignedReplay
import Proofs.SHA512Update.RISCV64CallSites

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Branch Instruction)
open Crypto.RISCV64.SailPort (validPoly RegisterMachine DecodeProfile ChunkImageDecodeAt polyInstruction)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess ScopedSeedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def refillGate : List Op := [scalar (.addi 5 0 128#64) 4, scalar (.branch .ltu 19 5 80#64) 4]
def refillGateImage := (update.drop 38).take 2

theorem refillGate_checked :
    checkFragment refillGateImage 0 refillGate = true ∧
      (refillGateImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem refillGate_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < refillGateImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk refillGateImage s i := by
  have size : refillGateImage.length = 2 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · sail_decode32 (0x08000293#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillGateImage[j]!) 0)
  · sail_decode32 (0x0459e863#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk refillGateImage[j]!) 1)

def alignmentGate : List Op := [scalar (.andi 5 9 7#64) 4, scalar (.branch .ne 5 0 88#64) 4]
def alignmentGateImage := (update.drop 46).take 2

theorem alignmentGate_checked :
    checkFragment alignmentGateImage 0 alignmentGate = true ∧
      (alignmentGateImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem alignmentGate_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < alignmentGateImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk alignmentGateImage s i := by
  have size : alignmentGateImage.length = 2 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · sail_decode32 (0x0074f293#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk alignmentGateImage[j]!) 0)
  · sail_decode32 (0x04029c63#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk alignmentGateImage[j]!) 1)

def slowGate : List Op := [scalar (.addi 5 0 128#64) 4, scalar (.branch .ltu 18 5 (-64#64)) 4]
def slowGateImage := (update.drop 82).take 2

theorem slowGate_checked :
    checkFragment slowGateImage 0 slowGate = true ∧
      (slowGateImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem slowGate_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < slowGateImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk slowGateImage s i := by
  have size : slowGateImage.length = 2 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · sail_decode32 (0x08000293#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk slowGateImage[j]!) 0)
  · sail_decode32 (0xfc5960e3#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk slowGateImage[j]!) 1)

def slowSetup : List Op := [scalar (.addi 7 8 72#64) 4]
def slowSetupImage := (update.drop 84).take 1

theorem slowSetup_checked :
    checkFragment slowSetupImage 0 slowSetup = true ∧
      (slowSetupImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem slowSetup_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < slowSetupImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk slowSetupImage s i := by
  have size : slowSetupImage.length = 1 := by decide
  rw [size] at index
  have eq : i = 0 := by omega
  subst i
  sail_decode32 (0x04840393#32) in s under profile as polyInstruction
    agrees ((fun j => decodeChunk slowSetupImage[j]!) 0)

def slowAdvance : List Op := [scalar (.addi 18 18 (-128#64)) 4]
def slowAdvanceImage := (update.drop 91).take 1

theorem slowAdvance_checked :
    checkFragment slowAdvanceImage 0 slowAdvance = true ∧
      (slowAdvanceImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem slowAdvance_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < slowAdvanceImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk slowAdvanceImage s i := by
  have size : slowAdvanceImage.length = 1 := by decide
  rw [size] at index
  have eq : i = 0 := by omega
  subst i
  sail_decode32 (0xf8090913#32) in s under profile as polyInstruction
    agrees ((fun j => decodeChunk slowAdvanceImage[j]!) 0)

def slowBack : List Op := [scalar (.jump (-50#64)) 2]
def slowBackImage := (update.drop 98).take 1

theorem slowBack_checked :
    checkFragment slowBackImage 0 slowBack = true ∧
      (slowBackImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem slowBack_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < slowBackImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk slowBackImage s i := by
  have size : slowBackImage.length = 1 := by decide
  rw [size] at index
  have eq : i = 0 := by omega
  subst i
  sail_decode16 (0xb7f9#16) in s under profile as polyInstruction
    agrees ((fun j => decodeChunk slowBackImage[j]!) 0)

theorem refill_gate_effect (s : CPU) :
    execute refillGate s = (s.advance (if (s.reg 19#5).toNat < 128 then 84 else 8)).put 5#5 128#64 := by
  by_cases h : s.regs[19].toNat < 128 <;>
    simp (config := {decide := true}) [refillGate, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance, CPU.put, CPU.reg,
      BitVec.ult, h, BitVec.add_assoc]

theorem alignment_gate_effect (s : CPU) :
    execute alignmentGate s =
      (s.advance (if s.reg 9#5 &&& 7#64 = 0#64 then 8 else 92)).put 5#5 (s.reg 9#5 &&& 7#64) := by
  by_cases h : s.regs[9] &&& 7#64 = 0#64 <;>
    simp (config := {decide := true}) [alignmentGate, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance, CPU.put, CPU.reg,
      h, BitVec.add_assoc]

theorem slow_gate_effect (s : CPU) :
    execute slowGate s =
      {s.put 5#5 128#64 with pc := s.pc + (if (s.reg 18#5).toNat < 128 then -60#64 else 8#64)} := by
  by_cases h : s.regs[18].toNat < 128 <;>
    simp (config := {decide := true}) [slowGate, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, CPU.advance, CPU.put, CPU.reg,
      BitVec.ult, h, BitVec.add_assoc]

theorem slow_setup_effect (s : CPU) :
    execute slowSetup s = (s.advance 4).put 7#5 (s.reg 8#5 + 72#64) := rfl

theorem slow_advance_effect (s : CPU) :
    execute slowAdvance s = (s.advance 4).put 18#5 (s.reg 18#5 - 128#64) := by
  simp [slowAdvance, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, BitVec.sub_eq_add_neg, CPU.advance]

theorem slow_back_effect (s : CPU) :
    execute slowBack s = {s with pc := s.pc + (-50#64)} := rfl

end Crypto.SHA512Update.RISCV64
