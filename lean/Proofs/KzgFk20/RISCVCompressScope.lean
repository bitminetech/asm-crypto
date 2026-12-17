import Proofs.KzgFk20.RISCVShifted
import Proofs.KzgFk20.RISCVRestoreCompression
import Proofs.KzgComputeCells.Ownership
import Proofs.ARM64.ImportedDisclosure

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU BorrowAgreement)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm restricted_scope)
open Crypto.ARM64.Imported (allPerm_true_iff disclosure_region_offset)
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
variable {base : Addr} {c : Caller base} {parent : BorrowScope} {serial physical actual t : CPU}

theorem fk_route (seen : c.cpu = view parent serial) :
    Delegated parent (scope base c.cpu) := by
  have perms : Crypto.HMACSHA256.RISCV64.ScopedPermissions parent c.cpu.mem := by
    rw [seen];exact restricted_scope _ _
  have read (p) (h : c.cpu.mem.canRead p 1 = true) := perms.read p (by
    simpa using (allPerm_true_iff _ _ _ _).mp (Bool.and_eq_true_iff.mp h).1 0 (by decide))
  have write (p) (h : c.cpu.mem.canWrite p 1 = true) := perms.write p (by
    simpa using (allPerm_true_iff _ _ _ _).mp h 0 (by decide))
  constructor
  · rintro p (⟨i,hit⟩|data|inp)
    · obtain ⟨j,rfl⟩ := disclosure_region_offset _ _ hit
      exact perms.exec _ ((allPerm_true_iff _ _ _ _).mp (c.placement i).executable j j.isLt)
    · exact read _ (c.readConstants p data)
    · exact read _ (c.readInput p inp)
  · rintro p (out|stack)
    · exact write _ (c.writeOutput p out)
    · exact write _ (c.writeFrame p stack)

theorem fk_seen (seen : c.cpu = view parent serial) :
    (clip c).cpu = view (scope base c.cpu) serial := by
  let q := scope base c.cpu
  have h := fk_route seen
  have idem (p : Addr) (flags : Option Arm64.Perm) :
      restrictPerm q p (restrictPerm parent p flags) = restrictPerm q p flags := by
    by_cases hit : q.protected p
    · have hp := h.protects p hit
      by_cases x : q.exclusive p
      · have ex := h.exclusive p x
        simp [restrictPerm,hit,hp,x,ex]
      · cases flags <;> simp [restrictPerm,hit,hp,x]
    · simp [restrictPerm,hit]
  change view q c.cpu = view q serial
  have id : restrictMem q (restrictMem parent serial.mem) = restrictMem q serial.mem := by
    apply Arm64.Memory.ext
    funext p
    cases val : serial.mem.cells p with
    | none => simp [restrictMem,val]
    | some a => simp only [restrictMem,val,Option.map_some,idem]
  conv => lhs; arg 2; rw [seen]
  change serial.write (restrictMem q (restrictMem parent serial.mem)) = _
  rw [id];rfl

private theorem exclusive_cell {p : Addr} {q : BorrowScope} (m : Arm64.Memory) (ex : q.exclusive p) :
    (restrictMem q m).cells p = m.cells p := by
  have h : q.protected p := .inr ex
  simp [restrictMem,restrictPerm,ex,h]

theorem fk_recover (seen : c.cpu = view parent serial)
    (small : view (scope base c.cpu) t = view (scope base c.cpu) physical)
    (before : ∀ p, ¬(scope base c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p)
    (after : ∀ p, ¬(scope base c.cpu).exclusive p → physical.mem.cells p = serial.mem.cells p) :
    t = view parent physical := by
  have pc : t.pc = physical.pc := by have h := congrArg CPU.pc small; exact h
  have regs : t.regs = physical.regs := by have h := congrArg CPU.regs small; exact h
  have mem : t.mem = restrictMem parent physical.mem := by
    apply Arm64.Memory.ext
    funext p
    by_cases ex : (scope base c.cpu).exclusive p
    · have eq := congrArg (fun z : CPU => z.mem.cells p) small
      change (restrictMem _ _).cells p = (restrictMem _ _).cells p at eq
      rw [exclusive_cell _ ex,exclusive_cell _ ex] at eq
      exact eq.trans (exclusive_cell _ ((fk_route seen).exclusive p ex)).symm
    · rw [before p ex,seen]
      change (restrictMem parent serial.mem).cells p = _
      simp only [restrictMem,after p ex]
  cases t;cases physical
  simp only [view,CPU.write,CPU.mk.injEq] at *
  exact ⟨pc,regs,mem⟩

#print axioms fk_recover
end Crypto.BlsG1Compress.RISCV64
