import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedSailPhases
import Proofs.SHA512.RISCV64Effect
import Proofs.SHA512.InitIV
import Proofs.RISCV64.Generated.SailSHA512InitDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Reference.SHA512Block (initial)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.SHA512 (derivedIV read_iv target_iv_bytes)

local notation "Init" => Crypto.SHA512.RISCV64.rvRun
local notation "InitCode" => Crypto.SHA512.rvOps
local notation "InitImage" => Crypto.SHA512.RISCV64Code

theorem seedInit_image : Crypto.SHA512SeedImage.RISCV64.init = InitImage := by decide +kernel

private theorem init_checked :
    checkFragment InitImage 0 InitCode = true ∧
      ((InitImage).all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem seedInit_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < (InitImage).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk InitImage m n := by
  apply sha512initDecodePart0 m profile
  have indexes : sha512initDecodeStarts0 = List.range (InitImage).length := by decide +kernel
  rw [indexes]
  exact List.mem_range.mpr bound

theorem seedInitCall_sail (s : CPU)
    (place : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init InitCode s (Init s)) :
    SeedPhase s (Init s) := by
  rw [seedInit_image] at place
  exact SeedPhase.segment place init_checked.1 init_checked.2 seedInit_decode

structure SeedInitInput (s : CPU) : Prop where
  operands : Crypto.SHA512.RISCV64.Operands s
  iv : ∀ j : Fin 64, s.mem.read8 (Crypto.SHA512.RISCV64.pool s + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec
  returnEven : (s.reg 1#5).toNat % 2 = 0

theorem publishedIV_reference : ∀ i : Fin 8, derivedIV i = initial.words.get i := by decide +kernel

structure SeedInitResult (s out : CPU) : Prop where
  words : ∀ i : Fin 8, out.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) = initial.words.get i
  zero : out.mem.read64 (s.reg 10#5 + 64#64) = 0#64
  status : out.reg 10#5 = 0#64
  returns : out.pc = s.reg 1#5
  kept : ∀ r : Reg, Crypto.SHA512.RISCV64.untouched r → r ≠ 10#5 → out.reg r = s.reg r
  outside : ∀ p : Addr, 72 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p

theorem seedInitCall_result (s : CPU) (ready : SeedInitInput s) : SeedInitResult s (Init s) := by
  obtain ⟨memory, status, pc, untouched⟩ := Crypto.SHA512.RISCV64.rv_effect s ready.operands
  refine ⟨?_, ?_, status, ?_, untouched, ?_⟩
  · intro i
    change (Init s).mem.read64 (Crypto.SHA512.RISCV64.buffer s + _) = _
    rw [memory, writeWords_word _ _ _ 9 i.val (by have := i.isLt; omega) (by decide),
      Crypto.SHA512.RISCV64.outputWord, if_pos i.isLt]
    exact (read_iv s.mem (Crypto.SHA512.RISCV64.pool s)
      (fun j => (ready.iv j).trans (by rw [target_iv_bytes.2])) i).trans (publishedIV_reference i)
  · rw [memory]
    exact writeWords_word _ _ _ 9 8 (by decide) (by decide)
  · exact pc.trans (align_link _ ready.returnEven)
  · intro p outside
    rw [memory]
    exact writeWords_outside _ _ _ _ _ outside

theorem seedInitCall_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (place : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init InitCode s (Init s)) :
    ScopedSeedPhase scope s (Init s) := by
  rw [seedInit_image] at place
  exact ScopedSeedPhase.segment place init_checked.1 init_checked.2 seedInit_decode

end Crypto.SHA512Block.RISCV64
