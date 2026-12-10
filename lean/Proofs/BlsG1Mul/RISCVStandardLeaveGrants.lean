import Proofs.BlsG1Mul.RISCVStandardLeaveReplay
import Proofs.BlsG1Mul.RISCVStandardPrologueGrants

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.AES128CTR.RISCV64 (FixedOperands)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants execute dataGrants_append)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def reloadAES : List Crypto.AES128CTR.RISCV64.Op :=
  frameSlots.map (fun slot => .core (Crypto.Poly1305.RISCV64.scalar
    (.load .double slot.register 2 (savedOffset 432 slot))
    (if (savedOffset 432 slot).toNat < 512 then 2 else 4)))

private theorem reload_shape : reload = reloadAES.map Op.core := by decide +kernel

private theorem lift_grants (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU)
    (h : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    DataGrants (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (tail.map Op.core) (op.step s)
    exact ⟨h.1, ih _ h.2⟩

private theorem reload_grants (s : CPU)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted s.mem = true) :
    DataGrants reload s := by
  rw [reload_shape]
  apply lift_grants
  have fixed : FixedOperands [2#5] reloadAES := .of_check (by decide +kernel)
  apply Crypto.AES128CTR.RISCV64.DataGrants.of_fixed_operands _ _ _ fixed
  intro op member a found
  have forms : reloadAES.filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
      (List.range 13).map (fun i => ⟨false, 2#5, BitVec.ofNat 64 (432 + 8 * i), Crypto.RISCV64.Width.double⟩) := by decide +kernel
  have inList := List.mem_filterMap.mpr ⟨op, member, found⟩
  rw [forms] at inList
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp inList
  exact reads i (List.mem_range.mp fits)

private theorem finish_grants (s : CPU) : DataGrants finish s := by
  simp (config := {decide := true}) [finish, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

private theorem zero_grants (s : CPU) : DataGrants zeroStatus s := by
  simp (config := {decide := true}) [zeroStatus, DataGrants, Op.accesses, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem leave_grants (s : CPU)
    (reads : ∀ i < 13,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted s.mem = true) :
    DataGrants leave s := by
  rw [leave_shape, dataGrants_append]
  refine ⟨zero_grants s, ?_⟩
  let t := execute zeroStatus s
  have e := zero_status_effect s
  have sameSP : t.reg 2#5 = s.reg 2#5 := e.2.2.2 2#5 (by decide)
  have sameMem : t.mem = s.mem := e.2.1
  have readsT (i) (hi : i < 13) :
      (Access.read (t.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted t.mem = true := by
    rw [sameSP, sameMem]
    exact reads i hi
  change DataGrants (reload ++ finish) t
  rw [dataGrants_append]
  exact ⟨reload_grants t readsT, finish_grants _⟩

#print axioms leave_grants
end Crypto.BlsG1Mul.Standard.RISCV64
