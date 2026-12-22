import Proofs.Secp256k1Verify.ARMScalarBindings
import Proofs.Secp256k1Verify.ScalarGeometry
import Proofs.Secp256k1PointAdd.ARMField
import Proofs.Secp256k1ModPow.ARMInvocation

namespace Crypto.Secp256k1.Verify.ARM64
open Sign (order same_limbs)
open Crypto.P256.PointLoad.ARM64 (fieldRead)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.Ed25519.ScalarMul.ARM64 (reordered reorder_effect)
open Crypto.Secp256k1.PointAdd.ARM64 (field_effect fieldRun FieldEffect fieldAccess)
open Arm64 (State)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.Baseline (Region)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {base sp pool j b v} {s : State}

theorem AtScalar.field_right (pos : AtScalar base sp pool j s) (right : (scalarAt j).right = some b) :
    s.readReg64 .x1 = b.address sp := by
  rw [pos.rhs,secondPtr,right]

theorem AtScalar.field_values (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 928 j b v) :
    (fieldRead s .x0).value = v (scalarAt j).left ∧
    (fieldRead s .x1).value = v b ∧ (fieldRead s .x2).value = order := by
  unfold fieldRead
  rw [pos.lhs,pos.field_right h.right,pos.modulus]
  exact ⟨h.state.read _,h.state.read _,h.literal.modulus⟩

theorem AtScalar.field_bounds (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 928 j b v) :
    (fieldRead s .x0).value < (fieldRead s .x2).value ∧ (fieldRead s .x1).value < (fieldRead s .x2).value := by
  unfold fieldRead
  rw [pos.lhs,pos.field_right h.right,pos.modulus]
  change valuesAt s.mem sp (scalarAt j).left < (readLimbs s.mem pool).value ∧
    valuesAt s.mem sp b < (readLimbs s.mem pool).value
  rw [h.literal.modulus]
  exact ⟨h.lhs,h.rhs⟩

theorem cell_rights (w : NativeWindow s.mem sp 928) (c : Cell) :
    ReadBlock s.mem (c.address sp) ∧ WriteBlock s.mem (c.address sp) := by
  obtain ⟨r,t⟩ := w.permit (scalar_cell w.toSpace c)
  have left := readable_block _ _ 0 r.valid r.read (by exact Nat.le_refl 32)
  have out := writable_block _ _ 0 t.valid t.write (by exact Nat.le_refl 32)
  rw [BitVec.add_zero] at left out
  exact ⟨left,out⟩

theorem AtScalar.field_access (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 928 j b v)
    (w : NativeWindow s.mem sp 928)
    (table : Readable s.mem (orderRecord pool)) :
    fieldAccess (fieldKind j) s := by
  have rd := readable_block _ _ 0 table.valid table.read (by decide : 32 ≤ 104)
  rw [BitVec.add_zero] at rd
  have left := (cell_rights w (scalarAt j).left).1
  have right := (cell_rights w b).1
  have out := (cell_rights w (scalarAt j).dst).2
  rcases field_kind j with add | mul
  · rw [add]
    change Crypto.Ed25519.ScalarAdd.ARM64.Access s
    constructor <;> simp only [pos.lhs,pos.field_right h.right,pos.output,pos.modulus]
    · exact ⟨left.first,left.second,left.third,left.fourth⟩
    · exact ⟨right.first,right.second,right.third,right.fourth⟩
    · exact ⟨rd.first,rd.second,rd.third,rd.fourth⟩
    · exact ⟨out.first,out.second,out.third,out.fourth⟩
  · rw [mul]
    obtain ⟨dst,l,r,m,mem,_⟩ := reorder_effect s
    change Crypto.P256.ModMul.ARM64.Operands (reordered s)
    constructor
    all_goals simp only [Crypto.P256.ModMul.ARM64.inverse,mem,dst,l,r,m,pos.lhs,
      pos.field_right h.right,pos.output,pos.modulus,h.literal.modulus,h.literal.inverse]
    · exact left
    · exact right
    · exact rd
    · exact Crypto.ARM64.Imported.caller_region_read _ _ table.valid table.read 32 8 (by decide : 40 ≤ 104)
    · exact order_modulus
    · exact out
    · exact h.rhs

end Crypto.Secp256k1.Verify.ARM64
