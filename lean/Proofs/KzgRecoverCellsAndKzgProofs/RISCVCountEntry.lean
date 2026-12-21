import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPending

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)

variable {l : Layout} {v : Input} {s t : CPU}

attribute [local irreducible] pending

theorem Entry.countEntry (h : Entry l v s) (enough : required 0 ≤ v.capacity) :
    Gate.Entry v s.pc l.cells.area.base (pending s) := by
  obtain ⟨pc,b,len,mem⟩ := h.checked enough
  have cells : (pending s).reg 19 = l.cells.area.base := congrArg Registers.cells b
  refine ⟨pc,cells,?_,len⟩
  · change ((pending s).mem.read64 ((pending s).reg 19 + 16)).toNat = _
    rw [cells,mem]
    exact h.contents.counts.2

#print axioms Entry.countEntry
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
