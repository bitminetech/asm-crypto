import Proofs.Ed25519PublicKey.ARM64ReboundMulFinish
import Proofs.Ed25519PublicKey.ARM64ScalarBits
import Proofs.Ed25519PublicKey.ARM64MulRoundGeometry
import Proofs.Ed25519PublicKey.ARM64MulOperandBinding

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Ed25519.PublicKey (basePoint scalarMul pruneScalar)
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte_pruned)
open Crypto.Reference.SHA512Block (Word hashSeed)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
private theorem reboundMul_scalar {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (point : PointStart base s expanded seed) (memory : RootPointMemory base s expanded)
    (finished : ReboundMulFinish base s expanded) :
    ∀ i < 256, ∀ j : Fin 32,
      let loopState := mulAdded (mulPrefix (rootMultiplyEntry expanded) i)
      loopState.mem.read8 (loopState.readReg64 .x20 + BitVec.ofNat 64 j.val) =
        (prunedBytes (hashSeed seed))[j.val].toBitVec := by
  let entry := rootMultiplyEntry expanded
  let frame := memory.grants.frame
  let baseCopy := memory.grants.table
  let neutralGrants := memory.grants.neutral
  have entered := mulEntered_geometry entry frame baseCopy neutralGrants
  have args := pointArguments expanded
  have entryScalar : entry.readReg64 .x1 = entry.sp := args.2.1.trans args.2.2.2.2.1.symm
  have scalar : (mulEntered entry).readReg64 .x20 = entry.sp := entered.2.2.trans entryScalar
  intro i fits j
  let mid := mulPrefix entry i
  let loopState := mulAdded mid
  let p := entry.sp + BitVec.ofNat 64 j.val
  let off := 480 + j.val
  have pointer : loopState.readReg64 .x20 = entry.sp :=
    (mulAdded_keepsScalar (finished.placement.round ⟨i, fits⟩) (finished.resources i fits)).trans
      ((mulPrefix_keepsScalar finished.placement finished.resources i (by omega)).trans scalar)
  have position : p = (mulEntered entry).sp + BitVec.ofNat 64 off := by
    dsimp only [p, off]
    rw [entered.1, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have before := mulPrefix_keepsAbove finished.placement finished.resources i (by omega) off (by unfold off; omega)
    (by unfold off; have := j.isLt; omega)
  have after := mulAdded_keepsAbove (finished.placement.round ⟨i, fits⟩) (finished.resources i fits)
    off (by unfold off; omega) (by unfold off; have := j.isLt; omega)
  have beforeCell : mid.mem.cells p = (mulEntered entry).mem.cells p := by
    rw [position]
    exact before.2
  have afterCell : loopState.mem.cells p = mid.mem.cells p := by
    rw [position, ← before.1]
    exact after
  have initialCell : (mulEntered entry).mem.cells p = entry.mem.cells p :=
    mulEntered_keepsAbove entry frame baseCopy neutralGrants j.val (by have := j.isLt; omega)
  change loopState.mem.read8 (loopState.readReg64 .x20 + BitVec.ofNat 64 j.val) = _
  rw [pointer]
  exact (read8_of_cell p (afterCell.trans (beforeCell.trans initialCell))).trans
    ((congrArg (fun a : Word => entry.mem.read8 (a + BitVec.ofNat 64 j.val)) entryScalar.symm).trans (point.scalar j))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem reboundMul_reference {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (point : PointStart base s expanded seed) (memory : RootPointMemory base s expanded)
    (finished : ReboundMulFinish base s expanded)
    (baseSeparate : SnapshotSourceSeparate (mulPointers (rootMultiplyEntry expanded)) .x2 256)
    (baseValue : (pointAt (mulPointers (rootMultiplyEntry expanded))
      ((mulPointers (rootMultiplyEntry expanded)).readReg64 .x2)).point = basePoint)
    (coefficients : ∀ i < 256, CoefficientReads .addition
      (mulAddEntry (mulPrefix (rootMultiplyEntry expanded) i))) :
    (pointAt (mulReturned (rootMultiplyEntry expanded))
      ((rootMultiplyEntry expanded).readReg64 .x0)).point = scalarMul basePoint 256 (pruneScalar (hashSeed seed)) := by
  let m := rootMultiplyEntry expanded
  let g := memory.grants
  have entered := mulBaseSaved_geometry m g.frame g.table
  have neutral := mulEntered_initial m basePoint (pruneScalar (hashSeed seed)) entered.2.1 g.neutral
  have readBase := mulEntered_baseBinding m g.frame g.table baseSeparate g.neutral
  have baseBound := (congrArg Crypto.Ed25519.PublicKey.PointWords.point readBase).trans baseValue
  have operands := mulPrefix_operandBinding finished.placement finished.resources coefficients baseBound
  have getData i fits := (mulRoundBoundOperands (finished.placement.round ⟨i, fits⟩) (operands i fits)).1
  have counter := mulPrefix_counter finished.placement finished.resources
  have bit (i : Nat) (fits : i < 256) :
      scalarSelected (mulAdded (mulPrefix m i)) = decide (pruneScalar (hashSeed seed) / 2 ^ (255 - i) % 2 = 1) := by
    let j : Fin 32 := ⟨(255 - i) / 8, by omega⟩
    exact scalarSelected_round _ (pruneScalar (hashSeed seed)) i fits (counter i fits)
      ((reboundMul_scalar point memory finished i fits j).trans (scalarByte_pruned (hashSeed seed) j))
  exact mulReturned_reference finished.placement ⟨neutral, getData, counter, bit⟩ finished.tail

end Crypto.Ed25519.PublicKey.ARM64.Rebound
