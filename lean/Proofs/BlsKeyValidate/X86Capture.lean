import Proofs.BlsKeyValidate.X86Replay

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsKeyValidate.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move leaWord lea_word_effect)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations observations_append replay_observes)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants grants_from_events)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents)

open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (execute_append move_effect)

structure Captured (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 200#64
  input : t.regs.get .rdi = s.regs.get .rdi
  outputSaved : t.regs.get .rbp = s.regs.get .rsi
  scratch : t.regs.get .rsi = t.regs.get .rsp
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 24#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 152#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, lea_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

private theorem capture_forms (adx : Bool) :
    checkFragmentIn (bytes adx) 0 capture = true := by
  cases adx <;> decide +kernel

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
    [(pc + 10#64, ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩, []),
     (pc + 17#64, move .rbp .rsi, []), (pc + 20#64, leaWord .rsi .rsp 0 4, [])]

theorem capture_events (s : Cpu) (live : s.ms = none) :
    observations capture s = captureEvents s.rip (s.regs.get .rsp) := by
  rw [capture, observations_append, callerEnter, observations_append, pushes_events _ _ live]
  have saved := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute _ s = _ at saved
  rw [saved]
  have entered := caller_enter_execution s 152#64 7 live
  obtain ⟨entryLive, entryPc, _, _⟩ := entered_caller_state s 152#64 7
  simp only [callerEnter, saveSlots, List.map, List.cons_append, List.nil_append] at entered
  simp (config := {decide := true}) [observations, saveSlots, saveRegister,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step_sub_reg_imm, move, step_mov_reg_reg, leaWord, step_lea, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, captureEvents]
  all_goals rw [entered, entryPc] <;> simp [step_mov_reg_reg, entryLive, live, BitVec.add_assoc]
  all_goals rw [step_mov_reg_reg _ _ _ (entryLive.trans live), entryPc]
  all_goals simp [BitVec.add_assoc]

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
  · exact checked_supported (capture_forms false)


theorem capture_path {adx : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights)
    (live : s.ms = none) (grants : DataGrants rights capture s) :
    LinkedReplay (family adx base) rights s (captureEvents base (s.regs.get .rsp)) (execute capture s) := by
  obtain ⟨_, path⟩ := wrapper_replay (capture_forms adx) (by simpa using pc) image code
    grants (capture_effect s live).live
  have trace := (replay_observes path).trans (capture_events s live)
  rw [pc] at trace
  exact trace ▸ wrapper_link path

end Crypto.BlsKeyValidate.X86_64
