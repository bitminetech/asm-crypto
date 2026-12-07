import Proofs.SHA512Blocks.RISCV64FinalHandoff

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64 (ScopedSeedPhase SegmentAccess)
open Crypto.RISCV64.SailPort
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

def directCallImage := (update.drop 54).take 3
def directCallCode := [storeCount, pointCount, countDispatch 450#64]
def directEntry (s : CPU) := execute directCallCode s

theorem directCall_checked :
    checkFragment directCallImage 0 directCallCode = true ∧
      (directCallImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem directCall_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < directCallImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk directCallImage s i := by
  have size : directCallImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0xf4b2#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk directCallImage[i]!) 0)
  · sail_decode16 (0x10b0#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk directCallImage[i]!) 1)
  · sail_decode32 (0x1c2000ef#32) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk directCallImage[i]!) 2)

theorem directCall_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (site : SegmentAccess directCallImage directCallCode s (directEntry s)) :
    ScopedSeedPhase scope s (directEntry s) :=
  ScopedSeedPhase.segment site directCall_checked.1 directCall_checked.2 directCall_decode

theorem directCall_effect (s : CPU) : FinalCallView s (directEntry s) 454#64 :=
  countCall_effect s 450#64

end Crypto.SHA512Blocks.RISCV64.Caller
