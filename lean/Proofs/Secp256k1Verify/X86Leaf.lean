import Proofs.Secp256k1Verify.X86ScalarBindings
import Proofs.Secp256k1Verify.ScalarGeometry
import Proofs.Secp256k1PointAdd.X86FieldCalls

namespace Crypto.Secp256k1.Verify.X86_64
open Sign (order same_limbs)
open Crypto.P256.PointLoad.X86_64 (fieldRead MulFootprints)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open Crypto.Secp256k1.PointAdd.X86_64 (field_effect fieldRun FieldEffect fieldInputs fieldMemory)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {base sp pool j s b v}

theorem AtScalar.field_right (pos : AtScalar base sp pool j s) (right : (scalarAt j).right = some b) :
    s.regs.get .rsi = b.address sp := by
  rw [pos.rhs,secondPtr,right]

theorem AtScalar.field_values (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v) :
    (fieldRead s .rdi).value = v (scalarAt j).left ∧
    (fieldRead s .rsi).value = v b ∧ (fieldRead s .rdx).value = order := by
  unfold fieldRead
  rw [pos.lhs,pos.field_right h.right,pos.modulus]
  exact ⟨h.state.read _,h.state.read _,h.literal.modulus⟩

theorem AtScalar.field_bounds (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v) :
    (fieldRead s .rdi).value < (fieldRead s .rdx).value ∧ (fieldRead s .rsi).value < (fieldRead s .rdx).value := by
  unfold fieldRead
  rw [pos.lhs,pos.field_right h.right,pos.modulus]
  change valuesAt (byteView s.mem) sp (scalarAt j).left < (readLimbs (byteView s.mem) pool).value ∧
    valuesAt (byteView s.mem) sp b < (readLimbs (byteView s.mem) pool).value
  rw [h.literal.modulus]
  exact ⟨h.lhs,h.rhs⟩

theorem AtScalar.footprints (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v) :
    MulFootprints (reordered s) := by
  have w := h.shape.space
  have stack : Crypto.P256.ModMul.X86_64.stackRegion (reordered s) = substack sp 0 56 := by
    change (⟨s.regs.get .rsp - 48#64,56⟩ : Region) = _
    rw [pos.stack,Space.stack_zero]
    unfold Crypto.HMACSHA256.stackRegion
    congr 1
    bv_omega
  have scratch : Crypto.P256.ModMul.X86_64.scratchRegion (reordered s) = substack sp 8 48 := by
    change (⟨s.regs.get .rsp - 48#64,48⟩ : Region) = _
    rw [pos.stack]
    rfl
  have dst : Crypto.P256.ModMul.X86_64.resultRegion (reordered s) = slotAt sp (scalarAt j).dst.offset 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) pos.output
  have left : Crypto.P256.ModMul.X86_64.leftRegion (reordered s) = slotAt sp (scalarAt j).left.offset 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) pos.lhs
  have right : Crypto.P256.ModMul.X86_64.rightRegion (reordered s) = slotAt sp b.offset 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) (pos.field_right h.right)
  have tab : Crypto.P256.ModMul.X86_64.tableRegion (reordered s) = ⟨pool,40⟩ :=
    congrArg (fun p => (⟨p,40⟩ : Region)) pos.modulus
  have fit := w.stack 8 48 (by decide)
  constructor <;> simp only [stack,scratch,dst,left,right,tab]
  · exact (w.stack 0 56 (by decide)).1
  · exact fit.1
  · exact (scalar_cell w _).1
  · exact (scalar_cell w _).1
  · exact (scalar_cell w _).1
  · exact h.shape.short.1
  · exact scalar_fit w _ _ (by decide) _
  · exact scalar_fit w _ _ (by decide) _
  · exact scalar_fit w _ _ (by decide) _
  · exact fit.2.away h.shape.short.2

theorem AtScalar.field_access (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v)
    (link : canonical (base + BitVec.ofNat 64 (scalarPC (j.val+1))) = true) :
    fieldInputs (fieldKind j) s := by
  obtain ⟨left,right⟩ := pos.field_bounds h
  rcases field_kind j with add | mul
  · rw [add]
    refine ⟨pos.live,left,right,?_,?_,pos.link.symm ▸ link⟩
    · rw [pos.modulus,pos.output]
      exact h.shape.order_separate _
    · rw [pos.stack,pos.output]
      exact h.shape.space.link_separate (by decide) _
  · rw [mul]
    refine ⟨pos.footprints h,right,?_⟩
    rw [(pos.field_values h).2.2,pos.modulus,byteView_read64,h.literal.inverse]
    exact order_modulus

end Crypto.Secp256k1.Verify.X86_64
