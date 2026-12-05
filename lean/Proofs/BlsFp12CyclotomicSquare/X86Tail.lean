import Proofs.BlsFp12CyclotomicSquare.X86Context

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg Event)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.HMACSHA256.X86_64
  (returnCode restoredState restored_stack_and_link restored_register restored_live savedBase
    savedOffset frame_saved_word pushedMemory frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (caller_leave_execution execute_append)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord copy_prefix)
open Crypto.BlsFp12Conjugate (slice_inside copied_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def completed (s : Cpu) := execute (returnCode 776#64 7) s

structure Completed (start body out : Cpu) : Prop where
  committed : byteView out.mem = byteView body.mem
  ret : out.rip = start.mem.readSize .q (start.regs.get .rsp)
  stack : out.regs.get .rsp = start.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ k : Fin 6, out.regs.get (savedReg k) = start.regs.get (savedReg k)
  returnWord : body.mem.readSize .q (body.regs.get .rsp + 776#64 + 48#64) =
    start.mem.readSize .q (start.regs.get .rsp)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem finish {base : Val} (c : Invocation base) {s : Cpu}
    (ptr : Pointers c.cpu s) (live : s.ms = none)
    (saved : ∀ p, (parentSpill c.cpu).Contains p → (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p)
    (linkHeld : ∀ p, (link c.cpu).Contains p → (byteView s.mem).cells p = (byteView c.cpu.mem).cells p) :
    Completed c.cpu s (completed s) := by
  have epSp : (s.regs.get .rsp + 776#64) = savedBase c.cpu := by
    rw [ptr.work]
    change c.cpu.regs.get .rsp - 824#64 + 776#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have retAddr : savedBase c.cpu + 48#64 = (link c.cpu).base := by
    change c.cpu.regs.get .rsp - 48#64 + 48#64 = c.cpu.regs.get .rsp
    exact BitVec.sub_add_cancel _ _
  have returnWord : s.mem.readSize .q (s.regs.get .rsp + 776#64 + 48#64) =
      c.cpu.mem.readSize .q (link c.cpu).base := by
    rw [epSp, retAddr, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    have hit := caller_region_contains_offset _ c.linkValid i.val i.isLt
    exact linkHeld _ hit

  have canonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp + 776#64 + 48#64)) = true := by
    rw [returnWord]
    exact c.returnCanonical
  have exit : completed s = restoredState s 776#64 7 :=
    caller_leave_execution _ _ _ live canonical
  obtain ⟨sp, ip, mem⟩ := restored_stack_and_link s 776#64 7
  refine ⟨?_, ?_, ?_, ?_, ?_, returnWord⟩
  · rw [exit, mem]
  · rw [exit, ip]; exact returnWord
  · rw [exit, sp, epSp]
    change c.cpu.regs.get .rsp - 48#64 + 56#64 = _
    bv_omega
  · rw [exit, restored_live]; exact live
  · intro k
    rw [exit, restored_register, epSp]
    have slot : 8 * (5 - k.val) = savedOffset k := rfl
    rw [slot]
    have same : s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) =
        (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have bound : savedOffset k + j.val < 48 := by
        rw [← slot]
        have := k.isLt
        have := j.isLt
        omega
      have held := caller_region_contains_offset _ (parent_valid c) _ bound
      exact saved _ held

    rw [same, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu k

end Crypto.BlsFp12CyclotomicSquare.X86_64
