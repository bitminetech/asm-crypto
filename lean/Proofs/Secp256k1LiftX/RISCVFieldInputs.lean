import Proofs.Secp256k1LiftX.RISCVWindows
import Proofs.Secp256k1PointAdd.RISCVResources

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldCode Operands)
open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect reorder_memory nativeGrants)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded aligned_add)
open Crypto.P256.PointLoad.RISCV64 (lift_grants
  fieldRead)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModMul.RISCV64 (savedStack constantRegion leftRegion rightRegion resultRegion)


theorem scratch_address {base : BitVec 64} {i : CallIndex} {s u v : CPU} (regs : Registers base s u)
    (entry : EnteredCall i base u v) : savedStack v = (scratch s).base := by
  unfold savedStack scratch stackBuffer
  rw [entry.stack,regs.stack,locals_base,BitVec.sub_sub,stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.field_inputs {base : BitVec 64} {s : CPU} (c : Invocation base s) {u v : CPU} {i : CallIndex}
    (e : Engine base s u (before (keyX s) i)) (entry : EnteredCall i base u v)
    (addr : Addresses base s v i) (op : FieldOp) :
    Operands op v := by
  have val := addr.values (c.prepared e entry)
  have leftBound : (readLimbs v.mem (v.reg 10)).value < (readLimbs v.mem (v.reg 12)).value := by
    rw [val.leftWord,val.modulus]; exact val.leftBound
  have rightBound : (readLimbs v.mem (v.reg 11)).value < (readLimbs v.mem (v.reg 12)).value := by
    rw [val.rightWord,val.modulus]; exact val.rightBound
  have aligned : (v.reg 1).toNat % 2 = 0 := by
    rw [entry.link, BitVec.toNat_add]
    have baseEven := c.aligned
    have all : ∀ j : CallIndex, (BitVec.ofNat 64 (linkOffset j)).toNat % 2 = 0 := by decide +kernel
    have relativeEven := all i
    omega
  refine ⟨leftBound, rightBound, aligned, ?_⟩
  intro _
  have saved := scratch_address e.regs entry
  have frame : Crypto.P256.ModMul.RISCV64.stackRegion (reordered v) = scratch s := by
    unfold Crypto.P256.ModMul.RISCV64.stackRegion
    simp (config := {decide := true}) only [savedStack,reorder_effect]
    exact congrArg (fun p => Region.mk p 32) saved
  have tableFit : (regionSlice (modulusTable base) 0 40).Valid :=
    regionSlice_valid _ _ _ c.table.extent (by change 0 + 40 ≤ 104; decide)
  have tableWithin := regionSlice_inside (modulusTable base) 0 40 c.table.extent (by change 0 + 40 ≤ 104; decide)
  have outRegion : resultRegion (reordered v) = (work s).slot (plan i).result := by
    unfold resultRegion
    simp (config := {decide := true}) only [reorder_effect]
    rw [addr.result]
    rfl
  have leftArea : leftRegion (reordered v) = (work s).slot (plan i).left := by
    unfold leftRegion
    simp (config := {decide := true}) only [reorder_effect]
    rw [addr.left]
    rfl
  have rightArea : rightRegion (reordered v) = (storage base s).operand (plan i).right := by
    unfold rightRegion
    simp (config := {decide := true}) only [reorder_effect]
    rw [addr.right]
    exact congrArg (Region.mk _) (c.storage_valid.width _).symm |>.trans (by rfl)
  have modArea : constantRegion (reordered v) = regionSlice (modulusTable base) 0 40 := by
    unfold constantRegion
    simp (config := {decide := true}) only [reorder_effect]
    rw [addr.table]
    simp [regionSlice]
  refine ⟨⟨frame.symm ▸ c.scratch_valid,outRegion.symm ▸ c.work_valid.slot _,
    leftArea.symm ▸ c.work_valid.slot _,rightArea.symm ▸ c.storage_valid.operand _,
    modArea.symm ▸ tableFit,?_,?_,?_,?_⟩,?_⟩
  · rw [frame,outRegion]
    exact disjoint_subsets (c.storage_valid.nestedSlot _) c.scratch_nested (fun _ h => h)
  · rw [frame,leftArea]
    exact disjoint_subsets (c.storage_valid.nestedSlot _) c.scratch_nested (fun _ h => h)
  · rw [frame,rightArea]
    exact disjoint_subsets (c.storage_valid.nestedOperand _) c.scratch_nested (fun _ h => h)
  · rw [frame,modArea]
    exact disjoint_subsets c.stackTable (fun p h => c.storage_valid.nested p (c.scratch_nested p h)) tableWithin
  · unfold fieldRead
    rw [val.modulus,val.inverse]
    constructor <;> decide +kernel

end Crypto.Secp256k1.LiftX.RISCV64
