import Proofs.KzgFrPow.RISCVOutputCopy

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_subset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

attribute [local irreducible] powerFrame readyScan bodyOutput copiedOutput baseCopied

set_option maxRecDepth 8192 in
theorem Invocation.power_cell {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr)
    (notRound : ¬(operandSlots c.cpu).Contains p) (notResult : ¬(resultArea c.cpu).Contains p) :
    (copiedOutput c.cpu).mem.cells p = (powerFrame c.cpu).mem.cells p := by
  have apartAcc : ¬(originalAccumulator c.cpu).Contains p := fun h =>
    notRound (regionSlice_subset _ 80 32 0 144 c.stack_extent (by decide) (by decide) (by change 144 ≤ 256; decide) p h)
  have apartCopy : ¬(originalCopy c.cpu).Contains p := fun h =>
    notRound (regionSlice_subset _ 112 32 0 144 c.stack_extent (by decide) (by decide) (by change 144 ≤ 256; decide) p h)
  have noRound : ¬(roundStack (readyScan c.cpu)).Contains p := by
    rw [c.round_stack_range]
    exact notRound
  have afterBase : (baseCopied (powerFrame c.cpu)).mem.cells p = (powerFrame c.cpu).mem.cells p :=
    frame_after_copy (powerFrame c.cpu).mem (baseCopied (powerFrame c.cpu)).mem (powerFrame c.cpu).mem
      (originalCopy c.cpu) (sourceArea c.cpu).base c.base_copied_memory c.copy_valid rfl p apartCopy rfl
  have afterInit : (readyScan c.cpu).mem.cells p = (powerFrame c.cpu).mem.cells p :=
    frame_after_copy (baseCopied (powerFrame c.cpu)).mem (readyScan c.cpu).mem (powerFrame c.cpu).mem
      (originalAccumulator c.cpu) (linkedOne base).base c.ready_scan_memory c.acc_valid rfl p apartAcc afterBase
  have result := (c.body.frame p noRound).trans afterInit
  exact frame_after_copy (bodyOutput c.cpu).mem (copiedOutput c.cpu).mem (powerFrame c.cpu).mem
    (resultArea c.cpu) (originalAccumulator c.cpu).base c.output_copied c.resultExtent rfl p notResult result

theorem Invocation.power_saved_cell {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr)
    (saved : (powerSaved c.cpu).Contains p) : (copiedOutput c.cpu).mem.cells p = (powerFrame c.cpu).mem.cells p := by
  have apart : (operandSlots c.cpu).Disjoint (powerSaved c.cpu) :=
    regionSlices_disjoint _ 0 144 144 104 c.stack_extent (by decide) (by change 248 ≤ 256; decide)
  exact c.power_cell p (fun h => apart p ⟨h, saved⟩)
    (fun h => c.stackResult p ⟨power_save_contains c p saved, h⟩)

theorem Invocation.copied_value {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (readLimbs (copiedOutput c.cpu).mem (resultArea c.cpu).base).value = answer c.cpu := by
  let u := bodyOutput c.cpu
  have words := (write32_result u.mem (resultArea c.cpu).base (originalAccumulator c.cpu).base
    (readLimbs u.mem (originalAccumulator c.cpu).base)).mpr rfl
  rw [c.output_copied, words]
  exact c.body.value

end Crypto.Kzg.FrPow.RISCV64
