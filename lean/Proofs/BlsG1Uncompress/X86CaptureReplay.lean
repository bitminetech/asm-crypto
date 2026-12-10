import Proofs.BlsG1Uncompress.X86ReturnReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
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
    simp [observations, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, saveRegister, saveEvents, Regs.get_set_same]

def captureEvents (pc sp : Val) : List Event :=
  saveEvents pc sp saveSlots ++
    [(pc + 10#64, ⟨.bin .sub .q (.reg .rsp) (.imm 216), 7⟩, []),
     (pc + 17#64, move .rbx .rdi, []), (pc + 20#64, move .rbp .rsi, [])]

theorem capture_events (s : Cpu) (live : s.ms = none) :
    observations capture s = captureEvents s.rip (s.regs.get .rsp) := by
  rw [capture, observations_append, callerEnter, observations_append, pushes_events _ _ live]
  have saved := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute _ s = _ at saved
  rw [saved]
  have entered := caller_enter_execution s 216#64 7 live
  obtain ⟨entryLive, entryPc, _, _⟩ := entered_caller_state s 216#64 7
  simp only [callerEnter, saveSlots, List.map, List.cons_append, List.nil_append] at entered
  simp (config := {decide := true}) [observations, saveSlots, saveRegister,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step_sub_reg_imm, move, step_mov_reg_reg, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, captureEvents]
  all_goals rw [entered, entryPc] <;> simp [step_mov_reg_reg, entryLive, live, BitVec.add_assoc]
  all_goals rw [step_mov_reg_reg _ _ _ (entryLive.trans live), entryPc] <;> simp [BitVec.add_assoc]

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
      canonical p = true ∧ rights.writable p) : DataGrants rights capture s := by
  apply grants_from_events
  · intro e he a ha p hit
    rw [capture_events s live, captureEvents, List.mem_append] at he
    rcases he with pushes | moves
    · obtain ⟨i, fits, rfl⟩ := capture_push_offset saveSlots _ _ pushes ha
      change i < 6 at fits
      exact writable i fits p hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at moves
      rcases moves with rfl | rfl | rfl <;> cases ha
  · exact checked_supported capture_checked

theorem capture_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (grants : DataGrants rights capture s) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute capture s) ∧
      events = captureEvents s.rip (s.regs.get .rsp) ∧ Captured s (execute capture s) ∧
      loaded x86Instructions base (execute capture s) := by
  have result := capture_effect s live
  obtain ⟨events, run⟩ := wrapper_replay capture_checked pc image entry grants result.live
  exact ⟨events, replay_linked run, (replay_observes run).trans (capture_events s live), result,
    replay_preserves_image run image entry⟩

theorem paired_capture_linked {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0#64) (pcB : b.rip = base + 0#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none) (stack : a.regs.get .rsp = b.regs.get .rsp)
    (grantsA : DataGrants rightsA capture a) (grantsB : DataGrants rightsB capture b) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute capture a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute capture b) ∧
      Captured a (execute capture a) ∧ Captured b (execute capture b) ∧
      loaded x86Instructions base (execute capture a) ∧ loaded x86Instructions base (execute capture b) := by
  obtain ⟨ea, runA, evA, ca, ia⟩ := capture_linked a pcA imageA entryA liveA grantsA
  obtain ⟨eb, runB, evB, cb, ib⟩ := capture_linked b pcB imageB entryB liveB grantsB
  have equal : ea = eb := by rw [evA, evB, pcA, pcB, stack]
  exact ⟨ea, runA, equal ▸ runB, ca, cb, ia, ib⟩

end Crypto.BlsG1Uncompress.X86_64
