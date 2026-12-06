import Proofs.SHA512Block.RISCV64SeedPrepare
import Proofs.SHA512Block.RISCV64OneBlockSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)
open Crypto.Reference.SHA512Block (Block seedBlock)
open Crypto.SHA512Block (paddedSeed blockFromBytes seedBlock_bytes)

def enterSeedCompressor : List Op :=
  [scalar (.add 10 0 8) 2, scalar (.add 11 0 18) 2,
    scalar (.addi 12 0 1#64) 2, .core (.core (.jal 1#5 92#64))]

def enterSeedCompressorImage := (final.drop 72).take 4

theorem enterSeedCompressor_decodes :
    enterSeedCompressorImage.mapM decodeChunk = some enterSeedCompressor := by decide +kernel

structure CompressionEntryView (s out : CPU) : Prop where
  pc : out.pc = s.pc + 98#64
  returns : out.reg 1#5 = s.pc + 10#64
  context : out.reg 10#5 = s.reg 8#5
  buffer : out.reg 11#5 = s.reg 18#5
  count : out.reg 12#5 = 1#64
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = s.mem
  preservedContext : out.reg 8#5 = s.reg 8#5
  preservedOutput : out.reg 9#5 = s.reg 9#5

theorem enterSeedCompressor_effect (s : CPU) :
    CompressionEntryView s (execute enterSeedCompressor s) := by
  constructor <;>
    simp (config := {decide := true}) [enterSeedCompressor, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

private theorem inputBytes_index (m : Arm64.Memory) (a : Addr) (n : Nat) (i : Nat)
    (bound : i < n) : (inputBytes m a n)[i]! = UInt8.ofBitVec (m.read8 (a + BitVec.ofNat 64 i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [inputBytes]
    | succ i =>
      simp only [inputBytes, List.getElem!_cons_succ]
      rw [ih _ _ (by omega), BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

private theorem inputBytes_length (m : Arm64.Memory) (a : Addr) (n : Nat) :
    (inputBytes m a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [inputBytes, ih]

set_option maxHeartbeats 1200000 in
theorem paddedInput_words (m : Arm64.Memory) (base : Addr) (seed : Vector UInt8 32)
    (prepared : ∀ i : Fin 128, m.read8 (base + BitVec.ofNat 64 i.val) = (paddedSeed seed)[i.val].toBitVec)
    (i : Fin 16) : messageWord m base i.val = (seedBlock seed).get i := by
  rw [← seedBlock_bytes seed]
  have packed : (blockFromBytes (paddedSeed seed)).get i =
      BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE
        ((List.range 8).map (fun j => (paddedSeed seed)[8 * i.val + j]!))) := by
    change (blockFromBytes (paddedSeed seed))[i.val] = _
    simp only [blockFromBytes, Vector.getElem_ofFn]
  rw [messageWord, packed]
  suffices same : inputBytes m (base + wordOffset i.val) 8 =
      (List.range 8).map (fun j => (paddedSeed seed)[8 * i.val + j]!) by rw [same]
  apply List.ext_getElem
  · simp [inputBytes_length]
  · intro j count inside
    have fit : j < 8 := by simpa [inputBytes_length] using count
    have cell : 8 * i.val + j < 128 := by have := i.isLt; omega
    have read := inputBytes_index m (base + wordOffset i.val) 8 j fit
    have addr : base + wordOffset i.val + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (8 * i.val + j) := by
      rw [wordOffset, BitVec.add_assoc, BitVec.ofNat_add]
    rw [addr, prepared ⟨_, cell⟩] at read
    rw [getElem!_pos (inputBytes m (base + wordOffset i.val) 8) j count] at read
    simp only [List.getElem_map, List.getElem_range]
    rw [getElem!_pos (paddedSeed seed) (8 * i.val + j) (by exact cell)]
    exact read.trans (UInt8.ofBitVec_toBitVec _)

end Crypto.SHA512Block.RISCV64
