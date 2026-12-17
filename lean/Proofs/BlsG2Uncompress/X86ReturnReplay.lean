import Proofs.BlsG2Uncompress.X86Return
import Proofs.BlsG2Uncompress.X86Dispatch
import Proofs.BlsG2Uncompress.X86CheckedFragments
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (checkFragmentIn DataGrants wrapper_replay_image)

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
      (s.rip, ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 10)), 5⟩, []) ::
      (s.rip + 5#64, ⟨.bin .add .q (.reg .rsp) (.imm 408), 7⟩, []) ::
        restoreEvents (s.rip + 12#64) (s.regs.get .rsp + 408#64) returnSlots := by
  change _ :: observations (returnCode 408#64 7)
    (step ⟨.mov .d (.reg .rax) (.imm (if ok then 0 else 10)), 5⟩ s) = _
  have agrees : ∀ i ∈ returnCode 408#64 7, ∀ t,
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
  let next := releaseFrame mid 408#64 7
  have later := pop_events returnSlots next live fixed
  have released : step ⟨.bin .add .q (.reg .rsp) (.imm 408#64), 7⟩ mid = next :=
    release_step mid 408#64 7 live
  change _ :: (_, _, _) :: rangeEvents _ (step ⟨.bin .add .q (.reg .rsp) (.imm 408#64), 7⟩ mid) = _
  rw [released]
  change _ :: _ :: rangeEvents (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) next = _
  rw [later]
  simp (config := {decide := true}) [next, releaseFrame, mid, statusSet, Regs.get_set_ne, BitVec.add_assoc,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem checked_supported {adx : Bool} {off : Nat} {ops : List Instr} (check : checkFragment adx off ops = true) : ∀ i ∈ ops, ∀ s,
    (Crypto.BlsFpNeg.X86_64.localAccesses s i).isSome = true := by
  induction ops generalizing off with
  | nil => simp
  | cons head tail ih =>
    simp only [checkFragment, checkFragmentIn, Bool.and_eq_true] at check
    intro i there s
    rcases List.mem_cons.mp there with rfl | later
    · have shape := Crypto.BlsG1Neg.X86_64.wrapper_form check.1.1.2
      cases shape with
      | scalar supported =>
        obtain ⟨form, same⟩ := supported
        rcases i with ⟨op, width⟩
        change op = form.op at same
        subst op
        cases form
        case count => rename_i increment width operand; cases increment <;> rfl
        all_goals rfl
      | negate same => subst i; rfl
    · exact ih check.2 i later s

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

theorem grants_from_events (ops : List Instr) (rights : Authority) (s : Cpu)
    (accesses : ∀ e ∈ observations ops s, ∀ a ∈ e.2.2, ∀ p,
      Crypto.X86_64.DataByte a p → canonical p = true ∧
        (if a.write then rights.writable p else rights.readable p))
    (supported : ∀ i ∈ ops, ∀ state, (Crypto.BlsFpNeg.X86_64.localAccesses state i).isSome = true) :
    DataGrants rights ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    obtain ⟨items, observed⟩ := Option.isSome_iff_exists.mp (supported i List.mem_cons_self s)
    refine ⟨⟨items, observed, ?_⟩, ih _ ?_ ?_⟩
    · intro a seen p hit
      exact accesses _ List.mem_cons_self a (by simpa only [observed, Option.getD_some] using seen) p hit
    · intro e hit
      exact accesses e (List.mem_cons_of_mem _ hit)
    · exact fun op hit => supported op (List.mem_cons_of_mem _ hit)

theorem return_grants (rights : Authority) (ok : Bool) (s : Cpu) (live : s.ms = none)
    (readable : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, s.regs.get .rsp + 408#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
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
  · exact checked_supported (return_checked false ok)

theorem profile_return_paired (fast ok : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 (returnOffset ok))
    (pcB : b.rip = base + BitVec.ofNat 64 (returnOffset ok))
    (imageA : loaded (instructions fast) base a) (imageB : loaded (instructions fast) base b)
    (entryA : CodeAuthority (instructions fast) base rightsA)
    (entryB : CodeAuthority (instructions fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (targetA : canonical (a.mem.readSize .q (a.regs.get .rsp + 408#64 + 48#64)) = true)
    (targetB : canonical (b.mem.readSize .q (b.regs.get .rsp + 408#64 + 48#64)) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (grantsA : DataGrants rightsA (ReturnLane ok) a) (grantsB : DataGrants rightsB (ReturnLane ok) b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute (ReturnLane ok) a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute (ReturnLane ok) b) ∧ events.length = 9 := by
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (return_checked fast ok) pcA imageA entryA grantsA
    (return_effect ok a liveA targetA).2.2.2.2
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (return_checked fast ok) pcB imageB entryB grantsB
    (return_effect ok b liveB targetB).2.2.2.2
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB, return_events ok a liveA, return_events ok b liveB, pcA, pcB, sameStack]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB), by rw [replay_observes runA, return_events ok a liveA]; rfl⟩

#print axioms return_events
#print axioms checked_supported
#print axioms grants_from_events
#print axioms return_grants
#print axioms profile_return_paired

end Crypto.BlsG2Uncompress.X86_64
