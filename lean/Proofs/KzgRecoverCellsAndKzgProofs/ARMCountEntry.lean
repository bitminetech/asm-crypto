import Proofs.KzgRecoverCellsAndKzgProofs.ARMPending

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)

variable {l : Layout} {v : Input} {s t : State}

theorem Entry.countEntry (h : Entry l v s) (enough : required 0 ≤ v.capacity) :
    Gate.Entry v s.pc l.cells.area.base (pending s) := by
  obtain ⟨pc,b,len,mem⟩ := h.checked enough
  have cells : (pending s).readReg64 .x21 = l.cells.area.base := congrArg Registers.cells b
  refine ⟨pc,cells,?_,len,?_ ⟩
  · change ((pending s).mem.read64 ((pending s).readReg64 .x21 + 16)).toNat = _
    rw [cells,mem]
    exact h.contents.counts.2
  · rw [cells,mem]
    exact BatchImages.header_read h.space.valid.cells (h.read .cells) 16 (by decide)

#print axioms Entry.countEntry
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
