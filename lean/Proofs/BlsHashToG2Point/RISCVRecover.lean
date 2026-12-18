import Proofs.BlsFp6Mul.RISCVMemoryView
import Proofs.BlsClearCofactor.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
variable {sc : BorrowScope} {s t a : CPU}

theorem exclusive_cell (s : CPU) (p : Addr) (w : sc.exclusive p) :
    (view sc s).mem.cells p = s.mem.cells p := by
  change (restrictMem sc s.mem).cells p = _
  have held : sc.protected p := .inr w
  cases h : s.mem.cells p with
  | none => simp [restrictMem,h]
  | some item =>
    obtain ⟨perm,byte⟩ := item
    cases perm <;> simp [restrictMem,restrictPerm,h,held,w]

theorem recover (eq : view sc s = view sc t)
    (left : ∀ p, ¬sc.exclusive p → s.mem.cells p = a.mem.cells p)
    (right : ∀ p, ¬sc.exclusive p → t.mem.cells p = a.mem.cells p) : s = t := by
  have pc : s.pc = t.pc := by have h := congrArg CPU.pc eq;exact h
  have regs : s.regs = t.regs := by have h := congrArg CPU.regs eq;exact h
  have mem : s.mem = t.mem := by
    ext p
    by_cases w : sc.exclusive p
    · rw [← exclusive_cell s p w,← exclusive_cell t p w,eq]
    · rw [left p w,right p w]
  cases s
  cases t
  exact CPU.mk.injEq .. |>.mpr ⟨pc,regs,mem⟩

#print axioms exclusive_cell
#print axioms recover

end Crypto.BlsHashToG2Point.RISCV64.Stages
