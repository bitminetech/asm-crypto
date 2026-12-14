import Proofs.BlsG2Double.X86Start
import Proofs.BlsG2Double.X86Emission
import Proofs.BlsFp12CyclotomicPow.X86Return
import Proofs.BlsFpPow.X86StandardStatus

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_register restored_live
  pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure ReturnReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = (layout c.cpu).work
  live : s.ms = none
  link : s.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

structure Returned (initial before out : Cpu) : Prop where
  pc : out.rip = initial.mem.readSize .q (linkRegion initial).base
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  memory : out.mem = before.mem

theorem return_facts {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s) :
    Returned c.cpu s (execute release s) := by
  let q := cleared s
  have qLive : q.ms = none := ready.live
  have qStack : q.regs.get .rsp = (layout c.cpu).work := by
    simpa only [q, cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using ready.stack
  have qLink : q.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := ready.link
  have eq : q.regs.get .rsp + 488#64 + 48#64 = (linkRegion c.cpu).base := by
    rw [qStack]
    change c.cpu.regs.get .rsp - 536#64 + 488#64 + 48#64 = c.cpu.regs.get .rsp
    bv_omega
  have target : canonical (q.mem.readSize .q (q.regs.get .rsp+488#64+48#64)) = true := by
    rw [eq,qLink]
    exact c.returnCanonical
  have final : execute release s = Crypto.HMACSHA256.X86_64.restoredState q 488#64 7 := by
    change execute (returnCode 488#64 7) (step zeroStatus s) = _
    rw [clear_effect s ready.live]
    exact Crypto.Poly1305.X86_64.caller_leave_execution _ _ _ qLive target
  rw [final]
  obtain ⟨sp,pc,memory⟩ := restored_stack_and_link q 488#64 7
  refine ⟨by rw [pc,eq,qLink], ?_, ?_, (restored_live ..).trans qLive, ?_, memory⟩
  · rw [sp,qStack]
    change c.cpu.regs.get .rsp-536#64+488#64+56#64 = c.cpu.regs.get .rsp+8#64
    bv_omega
  · intro i
    rw [restored_register]
    have addr : q.regs.get .rsp+488#64+BitVec.ofNat 64 (8*(5-i.val)) =
        (savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i) := by
      rw [qStack,saved_area_base]
      unfold savedBase savedOffset layout
      bv_omega
    rw [addr]
    have agreement : q.mem.readSize .q ((savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i)) := by
      apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
      intro j
      apply ready.saved
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change savedOffset i+j.val < 48
        have := i.isLt
        have := j.isLt
        unfold savedOffset
        omega)
    rw [agreement,saved_area_base,← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i
  · rw [Crypto.HMACSHA256.X86_64.restored_status]
    simp only [q, cleared, Regs.get_set_same]

end Crypto.BlsG2Double.X86_64
