import Proofs.BlsKeyValidatePoint.X86ParserResult
import Proofs.BlsG1Uncompress.X86ReturnReplay

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restored_stack_and_link restored_live restored_status)

open Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG1Uncompress.X86_64 (grants_from_events DataGrants)
open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

def statusSet (ok : Bool) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (if ok then 0#64 else 5#64), rip := s.rip + 5#64}

theorem status_effect (ok : Bool) (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 5)), 5⟩ s = statusSet ok s := by
  cases ok <;> rw [step_mov_reg_imm .d .rax _ (show Live s from live)] <;> rfl

def ReturnLane (ok : Bool) : List X86.Instr :=
  ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 5)), 5⟩ :: returnCode 168#64 7

def returnOffset (ok : Bool) : Nat := if ok then 391 else 414

theorem return_checked (adx ok : Bool) :
    checkFragmentIn (bytes adx) (returnOffset ok) (ReturnLane ok) = true := by
  cases adx <;> cases ok <;> decide +kernel

theorem return_effect (ok : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 168#64 + 48#64)) = true) :
    let out := execute (ReturnLane ok) s
    out.regs.get .rax = (if ok then 0#64 else 5#64) ∧
    out.regs.get .rsp = s.regs.get .rsp + 168#64 + 48#64 + 8#64 ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 168#64 + 48#64) ∧
    out.mem = s.mem ∧ out.ms = none := by
  let mid := statusSet ok s
  have stack : mid.regs.get .rsp = s.regs.get .rsp := by simp [mid, statusSet, Regs.get_set_ne]
  have mem : mid.mem = s.mem := rfl
  have midLive : mid.ms = none := live
  have target' : canonical (mid.mem.readSize .q (mid.regs.get .rsp + 168#64 + 48#64)) = true := by
    rw [stack, mem]; exact target
  change (execute (ReturnLane ok) s).regs.get .rax = _ ∧ _
  have run : execute (ReturnLane ok) s = execute (returnCode 168#64 7) mid := by
    change execute (returnCode 168#64 7) (step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 5)), 5⟩ s) = _
    rw [status_effect ok s live]
  rw [run, Crypto.Poly1305.X86_64.caller_leave_execution mid 168#64 7 midLive target']
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link mid 168#64 7
  refine ⟨?_, ?_, ?_, ?_, (restored_live ..).trans midLive⟩
  · rw [restored_status]; simp [mid, statusSet]
  · rw [sp, stack]
    bv_omega
  · rw [pc, stack, mem]
  · exact memory.trans mem

theorem return_saved (ok : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 168#64 + 48#64)) = true)
    (i : Fin 6) :
    (execute (ReturnLane ok) s).regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + 168#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let mid := statusSet ok s
  have stack : mid.regs.get .rsp = s.regs.get .rsp := by simp [mid, statusSet, Regs.get_set_ne]
  have mem : mid.mem = s.mem := rfl
  have midLive : mid.ms = none := live
  have target' : canonical (mid.mem.readSize .q (mid.regs.get .rsp + 168#64 + 48#64)) = true := by
    rw [stack, mem]; exact target
  change (execute (returnCode 168#64 7)
    (step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 5)), 5⟩ s)).regs.get _ = _
  rw [status_effect ok s live]
  change (execute (returnCode 168#64 7) mid).regs.get _ = _
  rw [Crypto.Poly1305.X86_64.caller_leave_execution mid 168#64 7 midLive target',
    Crypto.HMACSHA256.X86_64.restored_register, stack, mem]

private theorem plain_trace (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

private theorem restore_sp (s : Cpu) (item : GPR × Nat) (fixed : item.1 ≠ .rsp) :
    (restoreSlot s item).regs.get .rsp = s.regs.get .rsp + 8#64 := by
  simp only [restoreSlot, Regs.get_set_ne _ _ _ _ fixed, Regs.get_set_same]

private theorem pop_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    rangeEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (restoreSlot s item) live (fun p h => fixed p (List.mem_cons_of_mem _ h))
    change (_, _, _) :: rangeEvents (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (step (popInstruction item) s) = _
    rw [pop_step _ _ live, following, restore_sp _ _ kept]
    rfl

theorem return_events (ok : Bool) (s : Cpu) (live : s.ms = none) :
    observations (ReturnLane ok) s =
      (s.rip, ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 5)), 5⟩, []) ::
      (s.rip + 5#64, ⟨.bin .add .q (.reg .rsp) (.imm 168), 7⟩, []) ::
        restoreEvents (s.rip + 12#64) (s.regs.get .rsp + 168#64) returnSlots := by
  change _ :: observations (returnCode 168#64 7)
    (step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 5)), 5⟩ s) = _
  have agrees : ∀ i ∈ returnCode 168#64 7, ∀ t,
      Crypto.BlsFpNeg.X86_64.localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i found t
    simp only [returnCode, returnSlots, List.map, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [status_effect ok s live, plain_trace _ _ agrees]
  have fixed : ∀ item ∈ returnSlots, item.1 ≠ .rsp := by
    intro item member
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst item <;> decide
  let mid := statusSet ok s
  let next := releaseFrame mid 168#64 7
  have later := pop_events returnSlots next live fixed
  have released : step ⟨.bin .add .q (.reg .rsp) (.imm 168#64), 7⟩ mid = next :=
    release_step mid 168#64 7 live
  change _ :: (_, _, _) :: rangeEvents _ (step ⟨.bin .add .q (.reg .rsp) (.imm 168#64), 7⟩ mid) = _
  rw [released]
  change _ :: _ :: rangeEvents (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) next = _
  rw [later]
  simp (config := {decide := true}) [next, releaseFrame, mid, statusSet, Regs.get_set_ne, BitVec.add_assoc,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

private theorem return_pop_offset (slots : List (GPR × Nat)) (pc sp : Val)
    {e : Event} {a : Crypto.ARM64.Imported.DataAccess}
    (seen : e ∈ restoreEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i ≤ slots.length, a = ⟨false, sp + BitVec.ofNat 64 (8 * i), 8⟩ := by
  induction slots generalizing pc sp with
  | nil =>
    obtain rfl := List.mem_singleton.mp seen
    obtain rfl := List.mem_singleton.mp belongs
    exact ⟨0, by simp, by simp⟩
  | cons item tail ih =>
    rw [restoreEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, fits, whereAt⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [whereAt, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]

theorem return_grants (adx : Bool) (rights : Authority) (ok : Bool) (s : Cpu) (live : s.ms = none)
    (readable : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, s.regs.get .rsp + 168#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rights.readable p) : DataGrants rights (ReturnLane ok) s := by
  apply grants_from_events
  · intro e he a ha p hit
    rw [return_events ok s live] at he
    rcases List.mem_cons.mp he with rfl | rest
    · cases ha
    rcases List.mem_cons.mp rest with rfl | pops
    · cases ha
    obtain ⟨i, fits, rfl⟩ := return_pop_offset returnSlots _ _ pops ha
    change i ≤ 6 at fits
    exact readable i fits p hit
  · exact checked_supported (return_checked adx ok)

end Crypto.BlsKeyValidatePoint.X86_64
