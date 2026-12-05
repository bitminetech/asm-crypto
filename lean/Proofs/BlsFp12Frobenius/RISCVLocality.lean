import Proofs.BlsFp12Frobenius.RISCVWrapper
import Proofs.ModularAdd.RISCVReplay

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (Addr CPU Memory Access BorrowAgreement)
open Crypto.ARM64.Imported (canRead_cells_eq read8_of_cell)

def Op.width : Op → Nat
  | .ordinary op => op.width
  | .unsignedHalfword .. => 4

def Observation.Within (P : Addr → Prop) : Observation → Prop
  | .native a => a.Within P
  | .halfwordRead a => ∀ i < 2, P (a + BitVec.ofNat 64 i)

def Observation.permitted (m : Memory) : Observation → Bool
  | .native a => a.permitted m
  | .halfwordRead a => a.toNat % 2 == 0 && m.canRead a 2

theorem Observation.permitted_agrees {P : Addr → Prop} {s t : CPU} (h : BorrowAgreement P s t)
    {event : Observation} (inside : event.Within P) :
    event.permitted s.mem = event.permitted t.mem := by
  cases event with
  | native a => exact a.permitted_agrees s.mem t.mem P h.memory inside
  | halfwordRead a =>
    exact congrArg (fun b => (a.toNat % 2 == 0) && b)
      (canRead_cells_eq s.mem t.mem a 2 (fun i hi => h.memory _ (inside i hi)))

theorem Op.accesses_agree {P : Addr → Prop} {s t : CPU} (op : Op) (h : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  cases op with
  | ordinary op => rw [Op.accesses, Op.accesses, op.accesses_agree h]
  | unsignedHalfword dst base off =>
    simp only [Op.accesses, h.pc, CPU.reg, h.registers]

theorem Op.step_agrees {P : Addr → Prop} {s t : CPU} (op : Op) (agree : BorrowAgreement P s t)
    (inside : ∀ a ∈ op.accesses s, a.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | ordinary op =>
    exact op.step_agrees agree (fun a present => inside (.native a) (List.mem_map_of_mem present))
  | unsignedHalfword d r off =>
    let a := s.reg r + off.signExtend 64
    have rEq : s.reg r = t.reg r := by simp only [CPU.reg, agree.registers]
    have bytes : ∀ i < 2, P (a + BitVec.ofNat 64 i) :=
      inside (.halfwordRead a) (by simp [Op.accesses, a])
    have read : s.mem.read16 (s.reg r + off.signExtend 64) = t.mem.read16 (t.reg r + off.signExtend 64) := by
      rw [← rEq]
      change s.mem.read16 a = t.mem.read16 a
      unfold Arm64.Memory.read16
      rw [read8_of_cell _ (agree.memory _ (bytes 0 (by decide))),
        read8_of_cell _ (agree.memory _ (bytes 1 (by decide)))]
    exact ⟨by simp only [Op.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [Op.step, CPU.put, CPU.advance, agree.registers, read], agree.memory⟩

theorem Op.permissions (op : Op) (s : CPU) (p : Addr) : (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | ordinary op => exact op.permissions s p
  | unsignedHalfword _ _ _ => rfl

theorem Op.protected_cell (op : Op) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Observation.permitted s.mem) = true)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | ordinary op =>
    apply op.protected_cell s p _ unwritable
    exact List.all_eq_true.mpr fun a h => List.all_eq_true.mp allowed _ (List.mem_map_of_mem h)
  | unsignedHalfword _ _ _ => rfl

end Crypto.BlsFp12Frobenius.RISCV64
