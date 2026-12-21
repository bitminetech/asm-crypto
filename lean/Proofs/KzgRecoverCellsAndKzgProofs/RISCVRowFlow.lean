import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)


variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

def tested (s : CPU) := execute (code .test) s

theorem Row.test (h : Row l v u i s)
    (size : i ≤ v.cells.size) (pos : s.pc = c.base + 144#64) :
    Row l v u i (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.cells.size then 148#64 else 180#64) := by
  have limit := h.table.room.ready.hi
  have length := h.table.room.ready.lengths
  have bound : i < 2^64 := by omega
  have ix : (s.reg 24).toNat = i := by
    rw [h.current,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rw [tested,branch s]
  refine ⟨⟨h.same ?_ rfl rfl,?_⟩,rfl,?_⟩
  · simp [bank,Crypto.RISCV64.CPU.reg]
  · exact h.current
  · change s.pc + (if (s.reg 24).toNat < (s.reg 23).toNat then 4#64 else 36#64) = _
    rw [ix,h.size,pos]
    split <;> rw [BitVec.add_assoc] <;> rfl

theorem Row.gate (h : Row l v u i s) : Row l v u i (gated s) ∧ (gated s).mem = s.mem := by
  exact ⟨⟨h.same rfl rfl rfl,h.current⟩,rfl⟩

theorem gatedPC (pos : s.pc = c.base + 172#64) :
    (gated s).pc = c.base + (if s.reg 10 = 0 then 176#64 else 1104#64) := by
  change s.pc + (if s.reg 10 = 0 then 4#64 else 932#64) = _
  rw [pos]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem gatedStatus (s : CPU) : (gated s).reg 10 = s.reg 10 := by
  rfl

#print axioms Row.test
#print axioms Row.gate
#print axioms gatedPC
#print axioms gatedStatus
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
