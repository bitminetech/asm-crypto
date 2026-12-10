import Proofs.BlsG1Double.X86StandardStart
import Proofs.BlsG1Double.X86StandardEmission
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Double.Standard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_register restored_live
  pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)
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
  memory : out.mem = before.mem

theorem read64_agree (m n : Mem) (p : Val)
    (bytes : ∀ i : Fin 8, m.read (p + BitVec.ofNat 64 i.val) = n.read (p + BitVec.ofNat 64 i.val)) :
    m.readSize .q p = n.readSize .q p := by
  rw [Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
  intro i
  simp only [byteView, Arm64.Memory.ofFn, bytes]

theorem return_facts_core {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s) :
    Returned c.cpu s (execute (returnCode 488#64 7) s) := by
  have eq : s.regs.get .rsp + 488#64 + 48#64 = (linkRegion c.cpu).base := by
    rw [ready.stack]
    change c.cpu.regs.get .rsp - 536#64 + 488#64 + 48#64 = c.cpu.regs.get .rsp
    bv_omega
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp+488#64+48#64)) = true := by
    rw [eq,ready.link]
    exact c.returnCanonical
  rw [Crypto.Poly1305.X86_64.caller_leave_execution _ _ _ ready.live target]
  obtain ⟨sp,pc,memory⟩ := restored_stack_and_link s 488#64 7
  refine ⟨by rw [pc,eq,ready.link], ?_, ?_, (restored_live ..).trans ready.live,memory⟩
  · rw [sp,ready.stack]
    change c.cpu.regs.get .rsp-536#64+488#64+56#64 = c.cpu.regs.get .rsp+8#64
    bv_omega
  · intro i
    rw [restored_register]
    have addr : s.regs.get .rsp+488#64+BitVec.ofNat 64 (8*(5-i.val)) =
        (savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i) := by
      rw [ready.stack,saved_area_base]
      unfold savedBase savedOffset layout
      bv_omega
    rw [addr]
    have agreement : s.mem.readSize .q ((savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base+BitVec.ofNat 64 (savedOffset i)) := by
      rw [Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
      intro j
      simp only [byteView, Arm64.Memory.ofFn]
      congr 2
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


def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    X86.step clearStatus s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [clearStatus, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem return_facts {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s) :
    Returned c.cpu s (execute release s) ∧ (execute release s).regs.get .rax = 0#64 := by
  let cleared := X86.step clearStatus s
  have state := clear_effect s ready.live
  have ready' : ReturnReady c cleared := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [cleared,state,Regs.get_set_ne] using ready.stack
    · simpa [cleared,state] using ready.live
    · simpa [cleared,state] using ready.link
    · simpa [cleared,state] using ready.saved
  have facts := return_facts_core c ready'
  have shape : execute release s = execute (returnCode 488#64 7) cleared := by
    change execute (clearStatus :: returnCode 488#64 7) s = _
    rfl
  rw [shape]
  have target : canonical (cleared.mem.readSize .q (cleared.regs.get .rsp+488#64+48#64)) = true := by
    have eq : cleared.regs.get .rsp + 488#64 + 48#64 = (linkRegion c.cpu).base := by
      rw [ready'.stack]
      change c.cpu.regs.get .rsp - 536#64 + 488#64 + 48#64 = c.cpu.regs.get .rsp
      bv_omega
    rw [eq,ready'.link]; exact c.returnCanonical
  constructor
  · exact ⟨facts.pc,facts.stack,facts.saved,facts.live,by simpa [cleared,state] using facts.memory⟩
  · rw [Crypto.Poly1305.X86_64.caller_leave_execution _ _ _ ready'.live target,
      Crypto.HMACSHA256.X86_64.restored_status]
    simp [cleared,state,Regs.get_set_same]

end Crypto.BlsG1Double.Standard.X86_64
