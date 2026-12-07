import Proofs.SHA512Blocks.RISCV64SeedFinalization
import Proofs.SHA512OneShot.RISCV64FinalClear

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64 (ScopedSeedPhase SegmentAccess)
open Crypto.SHA512OneShot.RISCV64 (clearSetup clearWord clearPrefix)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)

def extraBuffersImage := (final.drop 33).take 3
def extraDispatchImage := (final.drop 36).take 3
def extraDispatchCode := [storeCount, pointCount, countDispatch 216#64]
def clearSetupImage := (final.drop 39).take 2
def clearWordImage := (final.drop 41).take 4

theorem extraBuffers_checked :
    checkFragment extraBuffersImage 0 passBuffersCode = true ∧
      (extraBuffersImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem extraBuffers_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < extraBuffersImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk extraBuffersImage s i := by
  have size : extraBuffersImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0x8522#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk extraBuffersImage[j]!) 0)
  · sail_decode16 (0x85ca#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk extraBuffersImage[j]!) 1)
  · sail_decode16 (0x4605#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk extraBuffersImage[j]!) 2)

theorem extraDispatch_checked :
    checkFragment extraDispatchImage 0 extraDispatchCode = true ∧
      (extraDispatchImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem extraDispatch_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < extraDispatchImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk extraDispatchImage s i := by
  have size : extraDispatchImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0xf4b2#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk extraDispatchImage[j]!) 0)
  · sail_decode16 (0x10b0#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk extraDispatchImage[j]!) 1)
  · sail_decode32 (0x0d8000ef#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk extraDispatchImage[j]!) 2)

theorem clearSetup_checked :
    checkFragment clearSetupImage 0 clearSetup = true ∧
      (clearSetupImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem clearSetup_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < clearSetupImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk clearSetupImage s i := by
  have size : clearSetupImage.length = 2 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · sail_decode16 (0x4281#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk clearSetupImage[j]!) 0)
  · sail_decode32 (0x07000313#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk clearSetupImage[j]!) 1)

private theorem clearWord_checked :
    checkFragment clearWordImage 0 clearWord = true ∧
      (clearWordImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem clearWord_decode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < clearWordImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk clearWordImage s i := by
  have size : clearWordImage.length = 4 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · sail_decode32 (0x005903b3#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk clearWordImage[j]!) 0)
  · sail_decode32 (0x0003b023#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk clearWordImage[j]!) 1)
  · sail_decode16 (0x02a1#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk clearWordImage[j]!) 2)
  · sail_decode32 (0xfe62ebe3#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk clearWordImage[j]!) 3)

def extraBuffers (s : CPU) := execute passBuffersCode s
def extraEntry (s : CPU) := execute extraDispatchCode (extraBuffers s)
def extraReturned (s : CPU) := returned (extraEntry s) 1
def clearStart (s : CPU) := execute clearSetup (extraReturned s)
def extraCleared (s : CPU) := clearPrefix (clearStart s) 14

structure ExtraPlacement (s : CPU) where
  buffers : SegmentAccess extraBuffersImage passBuffersCode s (extraBuffers s)
  dispatch : SegmentAccess extraDispatchImage extraDispatchCode (extraBuffers s) (extraEntry s)
  compressor : Subcall (extraEntry s) 1#64
  clear : SegmentAccess clearSetupImage clearSetup (extraReturned s) (clearStart s)
  zero : ∀ i : Fin 14, SegmentAccess clearWordImage clearWord (clearPrefix (clearStart s) i.val)
    (clearPrefix (clearStart s) (i.val + 1))

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

theorem extraDispatch_borrowed {scope : BorrowScope} {s : CPU}
    (buffers : SegmentAccess extraBuffersImage passBuffersCode s (extraBuffers s))
    (dispatch : SegmentAccess extraDispatchImage extraDispatchCode (extraBuffers s) (extraEntry s)) :
    ScopedSeedPhase scope s (extraEntry s) :=
  (ScopedSeedPhase.segment buffers extraBuffers_checked.1 extraBuffers_checked.2 extraBuffers_decode).trans
    (ScopedSeedPhase.segment dispatch extraDispatch_checked.1 extraDispatch_checked.2 extraDispatch_decode)

set_option maxRecDepth 8192 in
theorem extraFinal_borrowed {scope : BorrowScope} {s : CPU} (g : ExtraPlacement s)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (extraCleared s) := by
  obtain ⟨a, prepared⟩ := BorrowedPhase.fromSeed (extraDispatch_borrowed g.buffers g.dispatch) rights
  have ready := rights.preserved prepared.permissions
  obtain ⟨b, compression, _, _⟩ := g.compressor.publicTrace g.compressor ready ready ⟨rfl, fun _ _ => rfl⟩
  have clear : ScopedSeedPhase scope (extraReturned s) (clearStart s) :=
    ScopedSeedPhase.segment g.clear clearSetup_checked.1 clearSetup_checked.2 clearSetup_decode
  have zero : ScopedSeedPhase scope (clearStart s) (extraCleared s) :=
    ScopedSeedPhase.loop 14 (clearPrefix (clearStart s)) fun i =>
      ScopedSeedPhase.segment (g.zero i) clearWord_checked.1 clearWord_checked.2 clearWord_decode
  obtain ⟨c, tail⟩ := BorrowedPhase.fromSeed (clear.trans zero) (ready.preserved compression.permissions)
  exact ⟨a ++ b ++ c, (prepared.append compression).append tail⟩

end Crypto.SHA512Blocks.RISCV64.Caller
