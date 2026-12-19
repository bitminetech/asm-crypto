import Proofs.Secp256k1Verify.RISCVScalarBindings
import Proofs.Secp256k1Verify.ScalarGeometry
import Proofs.Secp256k1PointAdd.RISCVField

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order same_limbs)
open Crypto.P256.PointLoad.RISCV64 (fieldRead fieldMemory)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect)
open Crypto.Secp256k1.PointAdd.RISCV64 (field_effect fieldRun FieldEffect Operands)
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {base sp pool j s b v}

theorem AtScalar.field_right (pos : AtScalar base sp pool j s) (right : (scalarAt j).right = some b) :
    s.reg 11 = b.address sp := by
  rw [pos.rhs,secondPtr,right]

theorem AtScalar.field_values (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v) :
    (fieldRead s 10).value = v (scalarAt j).left ∧
    (fieldRead s 11).value = v b ∧ (fieldRead s 12).value = order := by
  unfold fieldRead
  rw [pos.lhs,pos.field_right h.right,pos.modulus]
  exact ⟨h.state.read _,h.state.read _,h.literal.modulus⟩

theorem AtScalar.field_bounds (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v) :
    (fieldRead s 10).value < (fieldRead s 12).value ∧ (fieldRead s 11).value < (fieldRead s 12).value := by
  unfold fieldRead
  rw [pos.lhs,pos.field_right h.right,pos.modulus]
  change valuesAt s.mem sp (scalarAt j).left < (readLimbs s.mem pool).value ∧
    valuesAt s.mem sp b < (readLimbs s.mem pool).value
  rw [h.literal.modulus]
  exact ⟨h.lhs,h.rhs⟩

theorem AtScalar.footprints (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v) :
    Crypto.P256.ModMul.RISCV64.Footprints (reordered s) := by
  have w := h.shape.space
  have stack : Crypto.P256.ModMul.RISCV64.stackRegion (reordered s) = substack sp 0 32 := by
    unfold Crypto.P256.ModMul.RISCV64.stackRegion Crypto.P256.ModMul.RISCV64.savedStack
    rw [reorder_effect]
    simp (config := {decide := true}) [substack,Crypto.HMACSHA256.stackRegion]
    exact pos.stack
  have dst : Crypto.P256.ModMul.RISCV64.resultRegion (reordered s) = slotAt sp (scalarAt j).dst.offset 32 := by
    simp (config := {decide := true}) [Crypto.P256.ModMul.RISCV64.resultRegion,reorder_effect,slotAt]
    exact pos.output
  have left : Crypto.P256.ModMul.RISCV64.leftRegion (reordered s) = slotAt sp (scalarAt j).left.offset 32 := by
    simp (config := {decide := true}) [Crypto.P256.ModMul.RISCV64.leftRegion,reorder_effect,slotAt]
    exact pos.lhs
  have right : Crypto.P256.ModMul.RISCV64.rightRegion (reordered s) = slotAt sp b.offset 32 := by
    simp (config := {decide := true}) [Crypto.P256.ModMul.RISCV64.rightRegion,reorder_effect,slotAt]
    exact pos.field_right h.right
  have tab : Crypto.P256.ModMul.RISCV64.constantRegion (reordered s) = ⟨pool,40⟩ := by
    simp (config := {decide := true}) [Crypto.P256.ModMul.RISCV64.constantRegion,reorder_effect]
    exact pos.modulus
  have fit := w.stack 0 32 (by decide)
  constructor <;> simp only [stack,dst,left,right,tab]
  · exact fit.1
  · exact (scalar_cell w _).1
  · exact (scalar_cell w _).1
  · exact (scalar_cell w _).1
  · exact h.shape.short.1
  · exact scalar_fit w _ _ (by decide) _
  · exact scalar_fit w _ _ (by decide) _
  · exact scalar_fit w _ _ (by decide) _
  · exact fit.2.away h.shape.short.2

theorem AtScalar.field_access (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v)
    (al : base.toNat % 2 = 0) : Operands (fieldKind j) s := by
  obtain ⟨left,right⟩ := pos.field_bounds h
  refine ⟨left,right,?_,fun _ => ⟨pos.footprints h,?_⟩⟩
  · rw [pos.link]
    have even : ∀ i : Fin 8, scalarPC (i.val+1) % 2 = 0 := by decide +kernel
    have := even j
    bv_omega
  · rw [(pos.field_values h).2.2,pos.modulus,h.literal.inverse]
    exact order_modulus

end Crypto.Secp256k1.Verify.RISCV64
