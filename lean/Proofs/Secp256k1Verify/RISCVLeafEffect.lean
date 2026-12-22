import Proofs.Secp256k1Verify.RISCVLeaf
import Proofs.Secp256k1PointAdd.RISCVField

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order same_limbs Stored store_limbs)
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

variable {base sp pool j b v} {s t : CPU}

theorem AtScalar.evaluate (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v)
    (al : base.toNat % 2 = 0) :
    ∃ words, FieldEffect (fieldKind j) s (fieldRun (fieldKind j) s) words := by
  have ready := pos.field_access h al
  exact field_effect _ _ ready

theorem AtScalar.produced (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v)
    {words : Words} (out : FieldEffect (fieldKind j) s t words) :
    Stored (fieldMemory (fieldKind j) s) t.mem ((scalarAt j).dst.address sp) (scalarStep v j (scalarAt j).dst) := by
  have result := out.memory
  rw [pos.output] at result
  have stored := store_limbs (m := (fieldMemory (fieldKind j) s)) (w := words) result
  have value := out.value
  obtain ⟨left,right,modulus⟩ := pos.field_values h
  rw [modulus,left,right,← h.state.read (scalarAt j).left,← h.state.read b,h.state.field h.right] at value
  rw [value] at stored
  exact stored

theorem AtScalar.scratch (pos : AtScalar base sp pool j s) (h : LeafData s.mem sp pool 992 j b v)
    (p : BitVec 64) (away : ¬ (substack sp 0 32).Contains p)
    :
    (fieldMemory (fieldKind j) s).cells p = s.mem.cells p := by
  rcases field_kind j with add|mul
  · rw [add]
    rfl
  · rw [mul]
    have eq : Crypto.P256.ModMul.RISCV64.stackRegion s = substack sp 0 32 := by
      rw [Crypto.P256.ModMul.RISCV64.stackRegion,Crypto.P256.ModMul.RISCV64.savedStack,pos.stack,Space.stack_zero]
      rfl
    apply Crypto.P256.ModMul.RISCV64.save_outside
    · rw [eq]; exact (h.shape.space.stack 0 32 (by decide)).1
    · rw [eq]; exact away

theorem ScalarAccess.field_step {j base v b} (launch : ScalarAccess base j s)
    (h : LeafData (scalarEntry j s).mem (s.reg 2) (s.reg 25) 992 j b v)
    {words : Words} (out : FieldEffect (fieldKind j) (scalarEntry j s) t words) :
    BufferUpdate s.mem t.mem (s.reg 2) 992 (scalarAt j).dst.offset 32 ∧
    ScalarState t.mem (s.reg 2) (j.val + 1) (scalarStep v j) := by
  have w := h.shape.space
  have stored := launch.positions.produced h out
  have update : BufferUpdate s.mem t.mem (s.reg 2) 992 (scalarAt j).dst.offset 32 := by
    apply BufferUpdate.child w (scalarAt j).dst.layout.2.1 (link := 0) (bytes := 32) (by decide)
    intro p stack output _
    have delta : 32 ≤ (p - (scalarAt j).dst.address (s.reg 2)).toNat :=
      Crypto.ARM64.Imported.caller_outside_delta _ (scalar_cell w (scalarAt j).dst).1 p output
    rw [stored.outside p delta,launch.positions.scratch h p stack,launch.called.memory,launch.setup.memory]
  refine ⟨update,?_⟩
  have start : ScalarState s.mem (s.reg 2) j.val v := by
    have child := h.state
    rw [launch.called.memory,launch.setup.memory] at child
    exact child
  exact start.advance j update stored.value

end Crypto.Secp256k1.Verify.RISCV64
