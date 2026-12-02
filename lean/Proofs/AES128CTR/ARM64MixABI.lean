import Proofs.AES128CTR.ARM64MixExecution
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (subImm)

private theorem row_abi (s : Arm64.State) : RegisterFrame nativeSaved s (runMixRow s) := by
  let loaded := runDecoded [loadMixRow] s
  let shifted := runDecoded shiftRowsCode loaded
  let branched := runDecoded [skipMixColumns] shifted
  have load : RegisterFrame nativeSaved s loaded := decoded_register_frame _ _ _ (by decide +kernel)
  have shift : RegisterFrame nativeSaved loaded shifted := decoded_register_frame _ _ _ (by decide +kernel)
  have branch : RegisterFrame nativeSaved shifted branched := decoded_register_frame _ _ _ (by decide +kernel)
  have staged := (load.trans shift).trans branch
  have store (c : Arm64.State) : RegisterFrame nativeSaved c (runDecoded [saveMixRow] c) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  change RegisterFrame nativeSaved s (runDecoded [saveMixRow]
    (if mixColumnMode s then runDecoded (middleColumnsCode ++ [saveMixScratch]) branched else branched))
  by_cases mode : mixColumnMode s = true
  · rw [if_pos mode]
    let checked := runDecoded (middleColumnsCode ++ [saveMixScratch]) branched
    have column : RegisterFrame nativeSaved branched checked := decoded_register_frame _ _ _ (by decide +kernel)
    exact (staged.trans column).trans (store checked)
  · rw [if_neg mode]
    exact staged.trans (store branched)

private theorem rows_abi (s : Arm64.State) (n : Nat) : RegisterFrame nativeSaved s (runMixRows s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    let prior := runMixRows s n
    have control : RegisterFrame nativeSaved (runMixRow prior) (mixIteration prior) :=
      decoded_register_frame _ mixRowControl _ (by decide +kernel)
    exact (ih.trans (row_abi prior)).trans control

private theorem columns_abi (s : Arm64.State) : RegisterFrame nativeSaved s (completeMixColumns s) := by
  let branched := runDecoded [skipFinalColumns] s
  have branch : RegisterFrame nativeSaved s branched := decoded_register_frame _ _ _ (by decide +kernel)
  change RegisterFrame nativeSaved s (if mixColumnMode s then
    runDecoded storeColumnsCode (runDecoded finishColumnsCode branched) else branched)
  by_cases mode : mixColumnMode s = true
  · rw [if_pos mode]
    let computed := runDecoded finishColumnsCode branched
    have finish : RegisterFrame nativeSaved branched computed := decoded_register_frame _ _ _ (by decide +kernel)
    have store : RegisterFrame nativeSaved computed (runDecoded storeColumnsCode computed) :=
      decoded_register_frame _ _ _ (by decide +kernel)
    exact (branch.trans finish).trans store
  · rw [if_neg mode]
    exact branch

private theorem xor_key_abi (s : Arm64.State) (n : Nat) :
    RegisterFrame nativeSaved s (applyRoundKey .round s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    let prior := applyRoundKey .round s n
    let body := runDecoded (roundKeyBody .round) prior
    have round : RegisterFrame nativeSaved prior body := decoded_register_frame _ _ _ (by decide +kernel)
    have control : RegisterFrame nativeSaved body (runRoundKeyStep .round prior) :=
      decoded_register_frame _ (roundKeyControl .round) _ (by decide +kernel)
    exact (ih.trans round).trans control

private theorem clear_abi (s : Arm64.State) : RegisterFrame nativeSaved s (clearIndex s) :=
  decoded_register_frame _ [clearMixIndex] _ (by decide +kernel)

set_option maxRecDepth 4096 in
theorem mix_register_frame (s : Arm64.State) : RegisterFrame nativeSaved s (executeMix s) := by
  let allocated := runDecoded [subImm .sp .sp 64#12] s
  let masks := runDecoded loadRowMasksCode allocated
  let ready := mixEntry s
  have allocation : RegisterFrame nativeSaved s allocated := decoded_register_frame _ _ _ (by decide +kernel)
  have load : RegisterFrame nativeSaved allocated masks := decoded_register_frame _ _ _ (by decide +kernel)
  have entry : RegisterFrame nativeSaved s ready := (allocation.trans load).trans (clear_abi masks)
  let afterRows := runMixRows ready 8
  let afterColumns := completeMixColumns afterRows
  let body := runMixRound ready
  have loop := (entry.trans (rows_abi ready 8)).trans (columns_abi afterRows)
  have xorKey : RegisterFrame nativeSaved s body :=
    (loop.trans (clear_abi afterColumns)).trans (xor_key_abi (clearIndex afterColumns) 8)
  exact xorKey.trans (decoded_register_frame _ mixReturnCode _ (by decide +kernel))

end Crypto.AES128CTR.ARM64
