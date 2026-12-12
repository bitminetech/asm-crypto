import Proofs.KzgBitReversal.X86TraceCore
import Proofs.KzgBitReversal.X86ExchangeReplay

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (saveCode saveSlots allocate releaseFrame release_step returnCode returnSlots
  restoreSlot popInstruction pop_step)

private theorem push_data {slots : List (GPR × Nat)} {s t : Cpu}
    (sLive : s.ms = none) (tLive : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    observedData ((slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) ++ [allocate .key]) s =
    observedData ((slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) ++ [allocate .key]) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨sStack, sNext⟩ := push_stack s slot.1 slot.2 sLive
    obtain ⟨tStack, tNext⟩ := push_stack t slot.1 slot.2 tLive
    simp only [List.map_cons, List.cons_append, observedData, push_access, Option.getD_some, stack]
    exact congrArg (_ :: ·) (ih sNext tNext (by rw [sStack, tStack, stack]))

theorem save_trace {s t : Cpu} (pc : s.rip = t.rip)
    (sLive : s.ms = none) (tLive : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    observations saveAndAllocate s = observations saveAndAllocate t := by
  apply fragment_public save_checked pc
  · rw [save_outcome s sLive]
    exact (Crypto.HMACSHA256.X86_64.entered_frame_live .key s).trans sLive
  · rw [save_outcome t tLive]
    exact (Crypto.HMACSHA256.X86_64.entered_frame_live .key t).trans tLive
  · change observedData (saveCode .key) s = observedData (saveCode .key) t
    exact push_data (slots := saveSlots) sLive tLive stack

private theorem pop_data {slots : List (GPR × Nat)} {s t : Cpu}
    (sLive : s.ms = none) (tLive : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    observedData (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      observedData (slots.map popInstruction ++ [⟨.ret, 1⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change [[DataAccess.mk false (s.regs.get .rsp) 8]] = [[DataAccess.mk false (t.regs.get .rsp) 8]]
    rw [stack]
  | cons slot tail ih =>
    have sStep := pop_step s slot sLive
    have tStep := pop_step t slot tLive
    have steps : (step (popInstruction slot) s).regs.get .rsp = (step (popInstruction slot) t).regs.get .rsp := by
      rw [sStep, tStep]
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ (safe slot List.mem_cons_self), Regs.get_set_same, stack]
    have sNext : (step (popInstruction slot) s).ms = none := by rw [sStep]; exact sLive
    have tNext : (step (popInstruction slot) t).ms = none := by rw [tStep]; exact tLive
    have dataS := pop_access s slot.1 slot.2
    have dataT := pop_access t slot.1 slot.2
    change localAccesses s (popInstruction slot) = _ at dataS
    change localAccesses t (popInstruction slot) = _ at dataT
    simp only [List.map_cons, List.cons_append, observedData, dataS, dataT, Option.getD_some, stack]
    exact congrArg (_ :: ·) (ih sNext tNext steps fun r inTail => safe r (List.mem_cons_of_mem _ inTail))

theorem exit_trace {s t : Cpu} (pc : s.rip = t.rip)
    (sLive : s.ms = none) (tLive : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (sEnd : (execute exit s).ms = none) (tEnd : (execute exit t).ms = none) :
    observations exit s = observations exit t := by
  apply fragment_public exit_checked pc sEnd tEnd
  rw [epilogue_code]
  change [] :: observedData (returnCode 8#64 4) (step clearStatus s) =
    [] :: observedData (returnCode 8#64 4) (step clearStatus t)
  have eqS : step clearStatus s = cleared s :=
    clear_effect s sLive
  have eqT : step clearStatus t = cleared t :=
    clear_effect t tLive
  rw [eqS, eqT]
  apply congrArg ([] :: ·)
  have l : (cleared s).ms = none := sLive
  have r : (cleared t).ms = none := tLive
  have sp := (clear_status_rsp s).trans (stack.trans (clear_status_rsp t).symm)
  generalize cleared s = u at l sp ⊢
  generalize cleared t = v at r sp ⊢
  change ([] :: observedData (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ u)) =
    ([] :: observedData (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ v))
  rw [release_step _ _ _ l, release_step _ _ _ r]
  apply congrArg ([] :: ·)
  apply pop_data (s := releaseFrame u 8#64 4) (t := releaseFrame v 8#64 4) l r
  · simp [releaseFrame, Regs.get_set_same, sp]
  · intro slot has
    simp [returnSlots] at has
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem transfer_data (s : Cpu) (live : s.ms = none) :
    observedData transferCode s =
      [[⟨false, s.regs.get .rsi, 8⟩], [⟨false, s.regs.get .rdi, 8⟩],
       [⟨true, s.regs.get .rsi, 8⟩], [⟨true, s.regs.get .rdi, 8⟩]] := by
  change observedData [loadWord .rax .rsi 0 3, loadWord .rdx .rdi 0 3,
    saveWord .rsi 0 .rdx 3, saveWord .rdi 0 .rax 3] s = _
  simp only [observedData]
  rw [load_access, read_word_state _ .rax .rsi live, load_access, read_word_state _ .rdx .rdi (by exact live),
    store_access, write_word_state _ .rsi .rdx (by exact live), store_access]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem exchange_step_trace {s t : Cpu} (pc : s.rip = t.rip)
    (sLive : s.ms = none) (tLive : t.ms = none) (left : s.regs.get .rsi = t.regs.get .rsi)
    (right : s.regs.get .rdi = t.regs.get .rdi)
    (sEnd : (execute exchange s).ms = none) (tEnd : (execute exchange t).ms = none) :
    observations exchange s = observations exchange t := by
  apply fragment_public exchange_checked pc sEnd tEnd
  rw [exchange_parts]
  simp only [observedData_append, cursor_data, exchange_branch_data, transfer_data s sLive,
    transfer_data t tLive, left, right]

end Crypto.KzgBitReversal.X86_64
