import Proofs.BlsCoreVerifyPoint.X86Linked
import Proofs.BlsSign.X86Release

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations observations_append replay_observes)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents rangeEvents)

private theorem pushes_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observations (slots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩)) s =
      saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨reg, len⟩ := item
    have effect : step ⟨.push .q (.reg reg), len⟩ s = saveRegister s (reg, len) := by
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Size.bytes]
    change (_, _, _) :: observations _ (step ⟨.push .q (.reg reg), len⟩ s) = _
    rw [effect, ih (saveRegister s (reg, len)) live]
    simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      saveRegister, saveEvents, Regs.get_set_same]

def captureEvents (pc sp : Val) : List Event :=
  saveEvents pc sp saveSlots ++
    [(pc + 10#64, ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩, []),
     (pc + 14#64, move .rbx .rdi, []), (pc + 17#64, move .rbp .rsi, []),
     (pc + 20#64, move .r12 .rdx, []), (pc + 23#64, move .r13 .rcx, []),
     (pc + 26#64, move .r14 .r8, [])]

theorem capture_events (s : Cpu) (live : s.ms = none) :
    observations entryCode s = captureEvents s.rip (s.regs.get .rsp) := by
  rw [entryCode, observations_append, callerEnter, observations_append, pushes_events _ _ live]
  have saved := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute _ s = _ at saved
  rw [saved]
  have entered := caller_enter_execution s 24#64 4 live
  obtain ⟨entryLive, entryPc, _, _⟩ := entered_caller_state s 24#64 4
  simp only [callerEnter, saveSlots, List.map, List.cons_append, List.nil_append] at entered
  simp (config := {decide := true}) [observations, saveSlots, saveRegister,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, move, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, captureEvents]
  all_goals rw [entered, entryPc]
  all_goals simp
  all_goals simp [step,Cpu.stopped,wellFormed2,Operand.isMem,entryLive,live,Cpu.writeOperand,Cpu.setRip,
    Cpu.setReg,entryPc,BitVec.add_assoc]

private theorem capture_push_offset (slots : List (GPR × Nat)) (pc sp : Val)
    {e : Event} {a : Crypto.ARM64.Imported.DataAccess}
    (seen : e ∈ saveEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i < slots.length, a = ⟨true, sp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ := by
  induction slots generalizing pc sp with
  | nil => simp [saveEvents] at seen
  | cons item tail ih =>
    obtain ⟨reg, len⟩ := item
    rw [saveEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, fits, relation⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [relation, BitVec.sub_sub, ← BitVec.ofNat_add,
        show 8 + 8 * (i + 1) = 8 * (i + 1 + 1) by omega]

theorem capture_grants (rights : Authority) (s : Cpu) (live : s.ms = none)
    (writable : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p →
      canonical p = true ∧ rights.writable p) : DataGrants rights entryCode s := by
  apply grants_from_events
  · intro e he a ha p hit
    rw [capture_events s live, captureEvents, List.mem_append] at he
    rcases he with pushes | moves
    · obtain ⟨i, fits, rfl⟩ := capture_push_offset saveSlots _ _ pushes ha
      change i < 6 at fits
      exact writable i fits p hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at moves
      rcases moves with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ha
  · exact checked_supported (capture_checked false)


theorem capture_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base) (live : s.ms = none)
    (image : loaded (bytes fast) base s)
    (code : CodeAuthority (bytes fast) base auth)
    (grants : DataGrants auth entryCode s) :
    LinkedReplay (profileWrapperFamily fast base) auth s (captureEvents base (s.regs.get .rsp))
      (execute entryCode s) := by
  obtain ⟨log,run⟩ := wrapper_replay_image (capture_checked fast) (by simpa using pc)
    image code grants (capture_effect s live).live
  have path := profile_wrapper_linked run
  rw [replay_observes run,capture_events s live,pc] at path
  exact path

#print axioms capture_events
#print axioms capture_grants
#print axioms capture_linked

end Crypto.BlsCoreVerifyPoint.X86_64.Wrapper
