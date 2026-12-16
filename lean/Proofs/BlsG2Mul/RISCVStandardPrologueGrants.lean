import Proofs.BlsG2Mul.RISCVStandardPrologueReplay
import Proofs.AES128CTR.RISCV64OperandGrants

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.AES128CTR.RISCV64 (FixedOperands)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def rest : List Crypto.AES128CTR.RISCV64.Op :=
  frameSlots.map (fun slot => .core (Crypto.Poly1305.RISCV64.scalar
    (.store .double slot.register 2 (savedOffset 576 slot))
    (if (savedOffset 576 slot).toNat < 512 then 2 else 4)))

private def head : Crypto.AES128CTR.RISCV64.Op :=
  .core (Crypto.Poly1305.RISCV64.scalar (.addi 2 2 (-688#64)) 4)

private theorem shape : span 0 14 = (.core head) :: rest.map Op.core := by decide +kernel

private theorem lift_grants (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU)
    (h : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    DataGrants (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (tail.map Op.core) (op.step s)
    exact ⟨h.1, ih _ h.2⟩

theorem prologue_grants (s : CPU)
    (writes : ∀ i < 13,
      (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (span 0 14) s := by
  let start := (s.advance 4).put 2 (s.reg 2 + (-688#64))
  have run : head.step s = start := rfl
  rw [shape]
  change (true = true) ∧ DataGrants (rest.map Op.core) (head.step s)
  rw [run]
  refine ⟨rfl, lift_grants rest start ?_⟩
  have fixed : FixedOperands [2#5] rest := .of_check (by decide +kernel)
  apply Crypto.AES128CTR.RISCV64.DataGrants.of_fixed_operands _ _ _ fixed
  intro op member a found
  have forms : rest.filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
      (List.range 13).map (fun i => ⟨true, 2#5, BitVec.ofNat 64 (576 + 8 * i), Crypto.RISCV64.Width.double⟩) := by decide +kernel
  have inList := List.mem_filterMap.mpr ⟨op, member, found⟩
  rw [forms] at inList
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp inList
  have hi := List.mem_range.mp fits
  have stack : start.reg 2#5 = s.reg 2#5 - 688#64 := by
    change ((s.advance 4).put 2#5 (s.reg 2#5 + (-688#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl]
    rw [← BitVec.sub_eq_add_neg]
  change (Access.write (start.reg 2#5 + BitVec.ofNat 64 (576 + 8 * i)) .double).permitted s.mem = true
  rw [stack]
  have address : s.reg 2#5 - 688#64 + BitVec.ofNat 64 (576 + 8 * i) =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact writes i hi

#print axioms prologue_grants
end Crypto.BlsG2Mul.Standard.RISCV64
