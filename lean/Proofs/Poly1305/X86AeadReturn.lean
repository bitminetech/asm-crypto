import Proofs.Poly1305.X86AeadInit
import Proofs.Poly1305.AeadState

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register
  restored_status restored_live returnSlots savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory)
open Crypto.X86_64 (Event DataByte savedReg byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

def aeadExitOffset : AeadMode → Nat
  | .seal => 0x168
  | .openPacket => 0x187

set_option maxRecDepth 8192 in
theorem exit_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (aeadExitOffset mode) (returnCode 168#64 7) = true := by
  cases mode
  · exact caller_frames_checked.2.2.2.1
  · exact caller_frames_checked.2.2.2.2.2

structure AeadReturnReady {base mode} (call : AeadInvocation base mode) (s : Cpu) : Prop where
  pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode)
  live : s.ms = none
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  saved : ∀ i : Fin 6, s.mem.readSize .q (savedBase call.cpu + BitVec.ofNat 64 (savedOffset i)) =
    call.cpu.regs.get (savedReg i)

theorem aead_return_observations (s : Cpu) (live : s.ms = none) :
    dataEvents (returnCode 168#64 7) s = some
      (([0, 8, 16, 24, 32, 40, 48] : List Nat).map
        fun i => readWord (s.regs.get .rsp + 168#64 + BitVec.ofNat 64 i)) := by
  rw [return_observations _ _ _ live]
  simp [popData, returnSlots, BitVec.add_assoc]

theorem AeadReplay.link_word {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) :
    s.mem.readSize .q (call.cpu.regs.get .rsp) = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) := by
  rw [byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  have member := caller_region_contains_offset (macLinkRegion call.cpu) call.linkExtent j j.isLt
  have stable : ¬call.authority.writable (call.cpu.regs.get .rsp + BitVec.ofNat 64 j.val) := by
    intro write
    rcases call.scopeRights.write _ write with stack | out
    · exact call.stackLink _ ⟨stack, member⟩
    · exact call.outputLink _ ⟨out, member⟩
  exact congrArg (fun b => some (none, b)) (prior.keeps_unwritable _ stable)

def ReturnTrace {base mode} (call : AeadInvocation base mode) (events : List Event) : Prop :=
  FragmentTrace (returnCode 168#64 7) (routineAddress base (aeadRoutine mode) +
    BitVec.ofNat 64 (aeadExitOffset mode))
    (([0, 8, 16, 24, 32, 40, 48] : List Nat).map
      fun i => readWord (aeadWorkspace call.cpu + 168#64 + BitVec.ofNat 64 i)) events

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_return {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) (ready : AeadReturnReady call s) :
    ∃ out events, AeadReplay mode base call.authority call.cpu (first ++ events) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        call.authority s (returnCode 168#64 7) events out ∧
      events.length = 8 ∧ out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) ∧
      out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64 ∧
      out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rax = s.regs.get .rax ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)) ∧ ReturnTrace call events := by
  let out := execute (returnCode 168#64 7) s
  have saveSP : s.regs.get .rsp + 168#64 = savedBase call.cpu := by
    rw [ready.stack, aeadWorkspace, callerStack, BitVec.sub_add_cancel]
    rfl
  have entrySP : s.regs.get .rsp + 168#64 + 48#64 = call.cpu.regs.get .rsp := by
    rw [saveSP, savedBase, BitVec.sub_add_cancel]
  have link : s.mem.readSize .q (s.regs.get .rsp + 168#64 + 48#64) =
      call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) := by
    rw [entrySP]
    exact prior.link_word call
  have exec : out = restoredState s 168#64 7 :=
    caller_leave_execution _ _ _ ready.live (link.symm ▸ call.returnCanonical)
  have live : out.ms = none := by rw [exec, restored_live]; exact ready.live
  have permits : DataGrants call.authority (returnCode 168#64 7) s := by
    apply data_grants_of_events (aead_return_observations s ready.live)
    intro a found p hp
    obtain ⟨i, belongs, rfl⟩ := List.mem_map.mp found
    obtain ⟨j, hj, rfl⟩ := hp
    change j < 8 at hj
    change Readable call.authority (s.regs.get .rsp + 168#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
    have inside : i ≤ 48 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    by_cases atLink : i = 48
    · subst i
      rw [entrySP]
      exact call.inputRead (macLinkRegion call.cpu) (by simp [aeadReads]) _
        (caller_region_contains_offset _ call.linkExtent j hj)
    · have step : i ≤ 40 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
        rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rw [saveSP, aead_saved, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (304 + (i + j)) (by omega)
  obtain ⟨events, complete, close⟩ := prior.fragment call (exit_fragment mode) ready.pc permits live
  obtain ⟨stack, returned, memory⟩ := restored_stack_and_link s 168#64 7
  refine ⟨out, events, complete, close, close.event_count, ?_, ?_, live, ?_, ?_, ?_, ?_⟩
  · rw [exec, returned, link]
  · rw [exec, stack, show s.regs.get .rsp + 168#64 + 56#64 =
      (s.regs.get .rsp + 168#64 + 48#64) + 8#64 by
      rw [BitVec.add_assoc (s.regs.get .rsp + 168#64) 48#64 8#64]
      rfl, entrySP]
  · rw [exec, memory]
  · rw [exec, restored_status]
  · intro i
    rw [exec, restored_register, saveSP]
    exact ready.saved i
  · apply FragmentTrace.of_replay close ready.pc live
    rw [aead_return_observations _ ready.live, ready.stack]

end Crypto.Poly1305.X86_64
