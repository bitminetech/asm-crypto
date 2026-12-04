import Proofs.KzgCellIndices.ARM64Loop
import Proofs.AES128CTR.ARM64Registers
import Proofs.Poly1305.ARM64Local

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Reference.KzgCellIndices
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame preservesRegisters)
open Crypto.Poly1305.ARM64 (localInstruction)

private theorem scan_preserves (indices : List IndexBytes) :
    (scanCode indices).all (preservesRegisters nativeSaved) = true := by
  induction indices with
  | nil => decide +kernel
  | cons index rest ih =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · simp only [scanCode, if_pos valid, List.all_append, ih, Bool.and_true]
        decide +kernel
      · simp only [scanCode, if_neg valid]
        decide +kernel

theorem scan_frame (indices : List IndexBytes) (s : Arm64.State) :
    RegisterFrame nativeSaved s (runDecoded (scanCode indices) s) :=
  decoded_register_frame nativeSaved _ _ (scan_preserves indices)

theorem scan_local (indices : List IndexBytes) : (scanCode indices).all localInstruction = true := by
  induction indices with
  | nil => decide +kernel
  | cons index rest ih =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · simp only [scanCode, if_pos valid, List.all_append, ih, Bool.and_true]
        decide +kernel
      · simp only [scanCode, if_neg valid]
        decide +kernel

end Crypto.KzgCellIndices.ARM64
