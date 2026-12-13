import Proofs.BlsG1Compress.X86ADXInvocation
import Proofs.BlsFp12CyclotomicPow.X86Return

namespace Crypto.BlsG1Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (restored_stack_and_link restored_register restored_live restored_status
  returnCode pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid)

structure ReturnReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  cursor : Cursor base c.cpu s 140
  link : s.mem.readSize .q (stack c.cpu) = c.cpu.mem.readSize .q (stack c.cpu)
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

structure Returned (initial before out : Cpu) : Prop where
  pc : out.rip = initial.mem.readSize .q (stack initial)
  stack : out.regs.get .rsp = stack initial + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  live : out.ms = none
  memory : out.mem = before.mem

def statusSet (s : Cpu) : Cpu := {s with regs := s.regs.set .rax 0#64, rip := s.rip+5#64}

theorem status_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = statusSet s := by
  rw [step_mov_reg_imm .d .rax 0 (show Live s from live)]
  rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5500000 in
theorem return_facts {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s) :
    Returned c.cpu s (execute finish s) := by
  have savedRSP : (statusSet s).regs.get .rsp = stack c.cpu - 168#64 := by
    simp only [statusSet, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact ready.cursor.stack
  have link : (statusSet s).regs.get .rsp + 120#64 + 48#64 = stack c.cpu := by
    rw [savedRSP]
    bv_omega
  have target : canonical ((statusSet s).mem.readSize .q ((statusSet s).regs.get .rsp + 120#64 + 48#64)) = true := by
    rw [link, show (statusSet s).mem = s.mem from rfl, ready.link]
    exact c.returnCanonical
  rw [show execute finish s = execute (returnCode 120#64 4) (step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s) from rfl,
    status_effect s ready.cursor.live]
  have live : (statusSet s).ms = none := ready.cursor.live
  rw [Crypto.Poly1305.X86_64.caller_leave_execution (statusSet s) 120#64 4 live target]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link (statusSet s) 120#64 4
  refine ⟨?_, ?_, ?_, ?_, (restored_live ..).trans ready.cursor.live, memory⟩
  · rw [pc, link, show (statusSet s).mem = s.mem from rfl, ready.link]
  · rw [sp, savedRSP]
    bv_omega
  · rw [restored_status]
    change (s.regs.set .rax 0#64).get .rax = 0#64
    exact Regs.get_set_same s.regs .rax 0#64
  · intro i
    rw [restored_register]
    have dst : (statusSet s).regs.get .rsp + 120#64 + BitVec.ofNat 64 (8 * (5 - Fin.val i)) =
        (savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i) := by
      rw [savedRSP, saved_area_eq]
      change stack c.cpu - 168#64 + 120#64 + BitVec.ofNat 64 (8 * (5 - Fin.val i)) =
        stack c.cpu - 48#64 + BitVec.ofNat 64 (savedOffset i)
      unfold savedOffset
      bv_omega
    rw [dst]
    have held : s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) := by
      apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
      intro j
      apply ready.saved
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (regionSlice_valid _ 1336 48 (frame_valid c) (by change 1336+48 ≤ 1384; decide)) _
        (by change savedOffset i + j.val < 48; unfold savedOffset; have := i.isLt; have := j.isLt; omega)
    rw [show (statusSet s).mem = s.mem from rfl, held, saved_area_eq, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu i

end Crypto.BlsG1Compress.X86_64.ADX
