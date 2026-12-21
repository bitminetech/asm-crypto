import Proofs.KzgRecoverCellsAndKzgProofs.X86Pending

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
open Crypto.X86_64 (byteView byteView_read64)
variable {l : Layout} {v : Input} {s t : Cpu}

theorem Entry.countEntry (h : Entry l v s) (enough : required 0 ≤ v.capacity)
    (dest : canonical (s.rip + 1374#64) = true)
    (below : canonical (s.rip + 1394#64) = true)
    (above : canonical (s.rip + 1414#64) = true) :
    Gate.Entry v s.rip l.cells.area.base (pending s) := by
  obtain ⟨pc,b,len,mem,live⟩ := h.checked enough
  have cells : (pending s).regs.get .r12 = l.cells.area.base := congrArg Registers.cells b
  refine ⟨pc,cells,?_,len,live,dest,below,above⟩
  · change ((pending s).mem.readSize .q ((pending s).regs.get .r12 + 16)).toNat = _
    rw [cells,mem,byteView_read64]
    exact (h.space.transport h.data (savedCount h.space.room)).counts.2

#print axioms Entry.countEntry
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
