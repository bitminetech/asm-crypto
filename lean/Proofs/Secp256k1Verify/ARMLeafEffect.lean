import Proofs.Secp256k1Verify.ARMLeaf
import Proofs.Secp256k1PointAdd.ARMField
import Proofs.Secp256k1ModPow.ARMInvocation

namespace Crypto.Secp256k1.Verify.ARM64
open Sign (order same_limbs Stored store_limbs)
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

variable {base sp pool j b v} {s t : State}

theorem AtScalar.evaluate (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 928 j b v)
    (w : NativeWindow s.mem sp 928)
    (table : Readable s.mem (orderRecord pool)) :
    ∃ words, FieldEffect (fieldKind j) s (fieldRun (fieldKind j) s) words := by
  have ready := pos.field_access h w table
  exact field_effect _ _ ready (pos.field_bounds h).1 (pos.field_bounds h).2

theorem AtScalar.produced (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 928 j b v)
    {words : Words} (out : FieldEffect (fieldKind j) s t words) :
    Stored s.mem t.mem ((scalarAt j).dst.address sp) (scalarStep v j (scalarAt j).dst) := by
  have result := out.memory
  rw [pos.output] at result
  have stored := store_limbs (m := s.mem) (w := words) result
  have value := out.value
  obtain ⟨left,right,modulus⟩ := pos.field_values h
  rw [modulus,left,right,← h.state.read (scalarAt j).left,← h.state.read b,h.state.field h.right] at value
  rw [value] at stored
  exact stored

theorem ScalarAccess.field_step {j base v b} (launch : ScalarAccess base j s)
    (h : LeafData (scalarEntry j s).mem (s.sp) (s.readReg64 .x26) 928 j b v)
    {words : Words} (out : FieldEffect (fieldKind j) (scalarEntry j s) t words) :
    BufferUpdate s.mem t.mem (s.sp) 928 (scalarAt j).dst.offset 32 ∧
    ScalarState t.mem (s.sp) (j.val + 1) (scalarStep v j) := by
  have w := h.shape.space
  have stored := launch.positions.produced h out
  have update : BufferUpdate s.mem t.mem (s.sp) 928 (scalarAt j).dst.offset 32 := by
    apply BufferUpdate.child w (scalarAt j).dst.layout.2.1 (link := 0) (bytes := 0) (by decide)
    intro p _ output _
    have delta : 32 ≤ (p - (scalarAt j).dst.address (s.sp)).toNat :=
      Crypto.ARM64.Imported.caller_outside_delta _ (scalar_cell w (scalarAt j).dst).1 p output
    rw [stored.outside p delta,launch.called.memory,launch.setup.memory]
  refine ⟨update,?_⟩
  have start : ScalarState s.mem (s.sp) j.val v := by
    have child := h.state
    rw [launch.called.memory,launch.setup.memory] at child
    exact child
  exact start.advance j update stored.value

end Crypto.Secp256k1.Verify.ARM64
