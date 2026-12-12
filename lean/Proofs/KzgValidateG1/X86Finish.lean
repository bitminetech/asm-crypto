import Proofs.KzgValidateG1.X86Admission
import Proofs.BlsKeyValidate.X86FinishTrace

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (observations replay_observes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreEvents restoreSlot
  rangeEvents releaseFrame release_step pop_step restored_stack_and_link restored_live
  restored_status restored_register pushedMemory frame_saved_memory frame_saved_word savedBase savedOffset)
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsKeyValidate.X86_64 (pop_access)
open Crypto.BlsG1Uncompress.X86_64 (CallerABI callerLink grants_from_events)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.X86_64.Linked (LinkedReplay)

private theorem observation_range (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

private theorem pops_trace (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    rangeEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (restoreSlot s item) live (fun p h => fixed p (List.mem_cons_of_mem _ h))
    have sp : (restoreSlot s item).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ kept, Regs.get_set_same]
    change (_, _, _) :: rangeEvents (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (step (popInstruction item) s) = _
    rw [pop_step _ _ live, following, sp]
    rfl

theorem leave_trace (s : Cpu) (live : s.ms = none) :
    observations (returnCode 8#64 4) s =
      (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, []) ::
      restoreEvents (s.rip + 4#64) (s.regs.get .rsp + 8#64) returnSlots := by
  have agrees : ∀ i ∈ returnCode 8#64 4, ∀ t,
      Crypto.BlsFpNeg.X86_64.localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i found t
    simp only [returnCode, returnSlots, List.map, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have fixed : ∀ item ∈ returnSlots, item.1 ≠ .rsp := by
    intro item member
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst item <;> decide
  rw [observation_range _ _ agrees]
  let next := releaseFrame s 8#64 4
  have later := pops_trace returnSlots next live fixed
  have released : step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s = next :=
    release_step s 8#64 4 live
  change _ :: rangeEvents _ (step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s) = _
  rw [released]
  change _ :: rangeEvents (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) next = _
  rw [later]
  simp [next, releaseFrame, Regs.get_set_same, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

def slots (s : Cpu) : Region := slice (workStack s) 2520 48

theorem slots_base (s : Cpu) : (slots s).base = savedBase s := by
  unfold slots workStack slice savedBase
  dsimp
  bv_omega

theorem slots_valid {adx base s actual} (r : Resources adx base s actual) : (slots s).Valid :=
  slice_valid _ _ _ (work_valid r.room) (by decide : 2520 + 48 ≤ 2568) (by decide)

theorem slots_inside {adx base s actual} (r : Resources adx base s actual) (p : Val)
    (h : (slots s).Contains p) : (workStack s).Contains p :=
  slice_inside _ _ _ (work_valid r.room) (by decide : 2520 + 48 ≤ 2568) (by decide) p h

def finishOffset (inf : Bool) : Nat := if inf then 242 else 268

def finishTrace (base sp : Val) (inf : Bool) : List Event :=
  let pc := base + BitVec.ofNat 64 (finishOffset inf)
  (pc, ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, []) ::
    restoreEvents (pc + 4#64) (sp - 48#64) returnSlots

structure Returned (s t u : Cpu) : Prop where
  abi : CallerABI s u
  memory : u.mem = t.mem
  value : u.regs.get .rax = t.regs.get .rax

theorem restore {adx base s t actual es} (r : Resources adx base s actual) (inf : Bool)
    (path : LinkedReplay (family adx base) (authority adx base s actual) s es t)
    (pc : t.rip = base + BitVec.ofNat 64 (finishOffset inf))
    (sp : t.regs.get .rsp = s.regs.get .rsp - 56#64) (live : t.ms = none)
    (saved : ∀ p, (slots s).Contains p → t.mem.read p = (pushedMemory s 6).read p) :
    LinkedReplay (family adx base) (authority adx base s actual) t (finishTrace base (s.regs.get .rsp) inf) (execute finish t) ∧
      Returned s t (execute finish t) := by
  have oldLink p (hit : (callerLink s).Contains p) : t.mem.read p = s.mem.read p :=
    path.keeps_unwritable p (fun w => r.separated p w.2 (.inr (.inr (.inr hit))))
  have sameLink := read_word_of_frame r.linkValid (fun p h => byteView_cells (oldLink p h)) 0 (by change 0 + 8 ≤ 8; decide)
  have linkWord : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    simpa [callerLink, BitVec.add_zero] using sameLink
  have popAt : t.regs.get .rsp + 8#64 = savedBase s := by rw [sp]; unfold savedBase; bv_omega
  have readAtLink : t.regs.get .rsp + 8#64 + 48#64 = s.regs.get .rsp := by rw [sp]; bv_omega
  have target : canonical (t.mem.readSize .q (t.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [readAtLink, linkWord]
    exact r.returnPC
  have outEq : execute finish t = Crypto.HMACSHA256.X86_64.restoredState t 8#64 4 :=
    Crypto.Poly1305.X86_64.caller_leave_execution t _ _ live target
  have outLive : (execute finish t).ms = none := by rw [outEq, restored_live]; exact live
  have check : checkFragmentIn (bytes adx) (finishOffset inf) finish = true := by cases adx <;> cases inf <;> decide +kernel
  have trace : observations finish t = finishTrace base (s.regs.get .rsp) inf := by
    rw [finish, leave_trace t live, pc, popAt]
    rfl
  have grants : BlsG1Uncompress.X86_64.DataGrants (authority adx base s actual) finish t := by
    apply grants_from_events
    · intro e he a ha p hp
      rw [trace, finishTrace] at he
      rcases List.mem_cons.mp he with rfl | hs
      · cases ha
      obtain ⟨i, hi, rfl⟩ := pop_access returnSlots _ _ hs ha
      obtain ⟨j, hj, rfl⟩ := hp
      change j < 8 at hj
      change i ≤ 6 at hi
      have owns : readAt adx base s (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
        by_cases last : i = 6
        · subst i
          have addr : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * 6) + BitVec.ofNat 64 j =
              (callerLink s).base + BitVec.ofNat 64 j := by unfold callerLink; bv_omega
          rw [addr]
          exact .inr (.inl (caller_region_contains_offset _ r.linkValid j hj))
        · have addr : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
              (slots s).base + BitVec.ofNat 64 (8 * i + j) := by
            rw [slots_base, BitVec.ofNat_add, BitVec.add_assoc]
            rfl
          rw [addr]
          exact .inl (slots_inside r _ (caller_region_contains_offset _ (slots_valid r)
            (8 * i + j) (by change _ < 48; omega)))
      exact ⟨r.canonical _ owns.protected, r.read _ owns, owns.protected⟩
    · exact checked_supported check
  obtain ⟨_, run⟩ := wrapper_replay check pc (path.keeps_code
    ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ r.ownCode) r.wrapper.code grants outLive
  obtain ⟨rsp, ret, mem⟩ := restored_stack_and_link t 8#64 4
  refine ⟨(replay_observes run |>.trans trace) ▸ wrapper_link run,
    ⟨⟨?_, ?_, ?_, outLive⟩, by rw [outEq, mem], ?_⟩⟩
  · rw [outEq, rsp, sp]; bv_omega
  · rw [outEq, ret, readAtLink, linkWord]
  · intro i
    rw [outEq, restored_register, popAt]
    have low : savedOffset i + 8 ≤ (slots s).bytes := by change 8 * (5 - i.val) + 8 ≤ 48; omega
    have same := read_word_of_frame (slots_valid r) (fun p h => byteView_cells (saved p h)) _ low
    rw [slots_base] at same
    have word := frame_saved_word .key s i
    rw [frame_saved_memory] at word
    exact same.trans word
  · rw [outEq, restored_status]

end Crypto.KzgValidateG1.X86_64
