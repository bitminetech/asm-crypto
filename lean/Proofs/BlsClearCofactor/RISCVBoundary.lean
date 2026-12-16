import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.BlsClearCofactor.RISCVBlocks

set_option autoImplicit false
namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.Linked (checkFragment Replay fragment_replay)
open Crypto.AES128CTR.RISCV64 (FixedOperands)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants execute dataGrants_append observations)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem lift_grants (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU)
    (h : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    DataGrants (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (tail.map Op.core) (op.step s)
    exact ⟨h.1, ih _ h.2⟩

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => Crypto.BlsClearCofactorImage.riscvInstructions
  address := fun _ => 0
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem enter_checked (s : CPU) : checkFragment (imagesAt s) .main 0 enter = true := by
  change checkFragment referenceImages .main 0 enter = true
  decide +kernel

private def saveOps : List Crypto.AES128CTR.RISCV64.Op :=
  saved.map (fun slot => .core (Crypto.Poly1305.RISCV64.scalar
    (.store .double slot.1 2 (BitVec.ofNat 64 slot.2)) 2))
private def loadOps : List Crypto.AES128CTR.RISCV64.Op :=
  saved.map (fun slot => .core (Crypto.Poly1305.RISCV64.scalar
    (.load .double slot.1 2 (BitVec.ofNat 64 slot.2)) 2))
private def adjust := scalar (.addi 2 2 (-112#64)) 2
private def endCode := [scalar (.addi 2 2 112) 2,scalar .ret 2]

private theorem enter_shape : enter = adjust :: saveOps.map Op.core := by decide +kernel
private theorem leave_shape : leave = loadOps.map Op.core ++ endCode := by decide +kernel

private theorem saveOps_grants (s : CPU)
    (rights : ∀ i < 13, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (saveOps.map Op.core) s := by
  apply lift_grants
  have fixed : FixedOperands [2#5] saveOps := .of_check (by decide +kernel)
  apply Crypto.AES128CTR.RISCV64.DataGrants.of_fixed_operands _ _ _ fixed
  intro op member a found
  have forms : saveOps.filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
      (List.range 13).map (fun i => ⟨true,2#5,BitVec.ofNat 64 (8 * i),Crypto.RISCV64.Width.double⟩) := by decide +kernel
  have inList := List.mem_filterMap.mpr ⟨op, member, found⟩
  rw [forms] at inList
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp inList
  exact rights i (List.mem_range.mp fits)

private theorem loadOps_grants (s : CPU)
    (rights : ∀ i < 13, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (loadOps.map Op.core) s := by
  apply lift_grants
  have fixed : FixedOperands [2#5] loadOps := .of_check (by decide +kernel)
  apply Crypto.AES128CTR.RISCV64.DataGrants.of_fixed_operands _ _ _ fixed
  intro op member a found
  have forms : loadOps.filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
      (List.range 13).map (fun i => ⟨false,2#5,BitVec.ofNat 64 (8 * i),Crypto.RISCV64.Width.double⟩) := by decide +kernel
  have inList := List.mem_filterMap.mpr ⟨op, member, found⟩
  rw [forms] at inList
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp inList
  exact rights i (List.mem_range.mp fits)

theorem enter_grants (s : CPU)
    (writes : ∀ i < 13,
      (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants enter s := by
  rw [enter_shape]
  change true = true ∧ DataGrants (saveOps.map Op.core) (adjust.step s)
  refine ⟨rfl, saveOps_grants _ ?_⟩
  intro i hi
  have stack : (adjust.step s).reg 2#5 = s.reg 2#5 - 112#64 := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-112#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl,← BitVec.sub_eq_add_neg]
  rw [stack]
  exact writes i hi

theorem leave_grants (s : CPU)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants leave s := by
  rw [leave_shape,dataGrants_append]
  exact ⟨loadOps_grants s reads,⟨rfl,rfl,trivial⟩⟩

#print axioms enter_grants
#print axioms leave_grants

theorem boundary (s : CPU) :
    checkFragment (imagesAt s) .main 28 savePointers = true ∧
    checkFragment (imagesAt s) .main 184 finish = true := by
  change checkFragment referenceImages .main 28 savePointers = true ∧
    checkFragment referenceImages .main 184 finish = true
  decide +kernel

private theorem check_same (s : CPU) (off : Nat) (ops : List Crypto.X25519.Invert.RISCV64.Op) :
    checkFragment (imagesAt s) .main off ops = checkFragment referenceImages .main off ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons op rest ih =>
    rw [checkFragment, checkFragment, ih]
    rfl

theorem sites (s : CPU) : ∀ n : Site,
    checkFragment (imagesAt s) .main (startOffset n.val) (block n) = true ∧
    startOffset (n.val+1) = callOffset n + 4 ∧ startOffset n.val ≤ callOffset n := by
  simp only [check_same]
  decide +kernel

theorem start_checked (s : CPU) : checkFragment (imagesAt s) .main 0 start = true := by
  rw [check_same]
  decide +kernel

#print axioms sites
end Crypto.BlsClearCofactor.RISCV64
