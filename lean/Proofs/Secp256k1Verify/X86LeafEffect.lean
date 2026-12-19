import Proofs.Secp256k1Verify.X86Leaf
import Proofs.Secp256k1PointAdd.X86FieldCalls

namespace Crypto.Secp256k1.Verify.X86_64
open Sign (order same_limbs Stored store_limbs)
open Crypto.P256.PointLoad.X86_64 (fieldRead MulFootprints)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open Crypto.Secp256k1.PointAdd.X86_64 (field_effect fieldRun FieldEffect fieldInputs fieldMemory)
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Region)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {base sp pool j b v} {s t : Cpu}

theorem AtScalar.evaluate (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v)
    (link : canonical (base + BitVec.ofNat 64 (scalarPC (j.val+1))) = true) :
    ∃ words, FieldEffect (fieldKind j) s (fieldRun (fieldKind j) s) words := by
  have ready := pos.field_access h link
  exact field_effect _ _ ready pos.live (by rw [pos.link]; exact link)

theorem AtScalar.produced (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v)
    {words : Words} (out : FieldEffect (fieldKind j) s t words) :
    Stored (fieldMemory (fieldKind j) s) (byteView t.mem) ((scalarAt j).dst.address sp) (scalarStep v j (scalarAt j).dst) := by
  have result := out.memory
  rw [pos.output] at result
  have stored := store_limbs (m := (fieldMemory (fieldKind j) s)) (w := words) result
  have value := out.value
  obtain ⟨left,right,modulus⟩ := pos.field_values h
  rw [modulus,left,right,← h.state.read (scalarAt j).left,← h.state.read b,h.state.field h.right] at value
  rw [value] at stored
  exact stored

theorem AtScalar.scratch (pos : AtScalar base sp pool j s) (h : LeafData (byteView s.mem) sp pool 920 j b v)
    (p : BitVec 64) (away : ¬ (substack sp 8 48).Contains p)
    (outside : 32 ≤ (p - (scalarAt j).dst.address sp).toNat)
    :
    (fieldMemory (fieldKind j) s).cells p = (byteView s.mem).cells p := by
  rcases field_kind j with add|mul
  · rw [add]
    simp only [fieldMemory,pos.output,Crypto.P256.ModAdd.X86_64.writeLimbs]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ outside
  · rw [mul]
    have fit := (h.shape.space.stack 8 48 (by decide)).1
    have far : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := by
      rw [Crypto.HMACSHA256.X86_64.savedBase,pos.stack]
      exact Crypto.ARM64.Imported.caller_outside_delta _ fit p away
    simp only [fieldMemory,byteView,Arm64.Memory.ofFn,Crypto.P256.ModMul.X86_64.pushed_byte s p far]

theorem ScalarAccess.field_step {auth j base v b} (launch : ScalarAccess base auth j s)
    (h : LeafData (byteView (scalarEntry j s).mem) (s.regs.get .rsp) (s.regs.get .r15) 920 j b v)
    {words : Words} (out : FieldEffect (fieldKind j) (scalarEntry j s) t words) :
    BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 (scalarAt j).dst.offset 32 ∧
    ScalarState (byteView t.mem) (s.regs.get .rsp) (j.val + 1) (scalarStep v j) := by
  have w := h.shape.space
  have stored := launch.positions.produced h out
  have update : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 (scalarAt j).dst.offset 32 := by
    apply BufferUpdate.child w (scalarAt j).dst.layout.2.1 (link := 8) (bytes := 48) (by decide)
    intro p stack output ret
    have delta : 32 ≤ (p - (scalarAt j).dst.address (s.regs.get .rsp)).toNat :=
      Crypto.ARM64.Imported.caller_outside_delta _ (scalar_cell w (scalarAt j).dst).1 p output
    rw [stored.outside p delta,launch.positions.scratch h p stack delta,launch.called.memory,launch.setup.memory,
      launch.setup.saved .rsp (by decide) (by decide) (by decide) (by decide),byteView_write64]
    have valid := (w.stack 0 8 (by decide)).1
    rw [Space.link_slot] at ret valid
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (Crypto.ARM64.Imported.caller_outside_delta _ valid p ret)
  refine ⟨update,?_⟩
  have start : ScalarState (byteView s.mem) (s.regs.get .rsp) j.val v := by
    have child := h.state
    rw [launch.called.memory,launch.setup.memory,
      launch.setup.saved .rsp (by decide) (by decide) (by decide) (by decide),byteView_write64] at child
    refine ⟨?_,child.canonical⟩
    intro c
    rw [← child.read c]
    apply congrArg Crypto.P256.ModAdd.Words.value
    symm
    apply same_limbs
    intro k
    have := k.isLt
    have fit := c.layout.2.1
    unfold Cell.address
    exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (by bv_omega)
  exact start.advance j update stored.value

end Crypto.Secp256k1.Verify.X86_64
