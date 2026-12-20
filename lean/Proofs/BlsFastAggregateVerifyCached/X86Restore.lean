import Proofs.BlsFastAggregateVerifyCached.X86Prologue
import Proofs.BlsFastAggregateVerifyCached.Frame
import Proofs.BlsFastAggregateVerifyCached.X86Return
import Proofs.BlsXmd.X86Restore

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)

open X86
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory savedBase pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg byteView)

structure Exit (a s : Cpu) : Prop where
  valid : (stackRegion (a.regs.get .rsp) 48).Valid
  stack : s.regs.get .rsp = a.regs.get .rsp - 376#64
  saved : Same (byteView (pushedMemory a 6)) (byteView s.mem) (stackRegion (a.regs.get .rsp) 48)
  live : s.ms = none
  link : s.mem.readSize .q (a.regs.get .rsp) = a.mem.readSize .q (a.regs.get .rsp)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

variable {a s : Cpu}

theorem Exit.saved_word (h : Exit a s) (i : Fin 6) :
    s.mem.readSize .q (s.regs.get .rsp + 328#64 + BitVec.ofNat 64 (8*(5 - i.val))) =
      a.regs.get (savedReg i) := by
  have addr : s.regs.get .rsp + 328#64 = savedBase a := by
    rw [h.stack]
    unfold savedBase
    bv_omega
  rw [addr]
  refine Eq.trans (b := (pushedMemory a 6).readSize .q (savedBase a + BitVec.ofNat 64 (8 * (5 - i.val)))) ?_ ?_
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply h.saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ h.valid _ (by
      change 8*(5 - i.val)+j.val < 48
      omega)
  · rw [← frame_saved_memory .entry]
    exact frame_saved_word .entry a i

theorem Exit.return_link (h : Exit a s) :
    s.mem.readSize .q (s.regs.get .rsp + 328#64 + 48#64) = a.mem.readSize .q (a.regs.get .rsp) := by
  rw [h.stack,show a.regs.get .rsp - 376#64 + 328#64 + 48#64 = a.regs.get .rsp by bv_omega,h.link]

theorem Exit.canonical (h : Exit a s) :
    canonical (s.mem.readSize .q (s.regs.get .rsp + 328#64 + 48#64)) = true := by
  rw [h.return_link]
  exact h.target

theorem Exit.abi (h : Exit a s) : BlsXmd.X86_64.Returned a (execute finish s) := by
  obtain ⟨_,stack,link,_,live⟩ := return_effect s h.live h.canonical
  refine ⟨live,?_,link.trans h.return_link,?_⟩
  · rw [stack,h.stack]
    bv_omega
  · intro i
    exact (return_saved s h.live h.canonical i).trans (h.saved_word i)

#print axioms Exit.saved_word
#print axioms Exit.return_link
#print axioms Exit.canonical
#print axioms Exit.abi

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
