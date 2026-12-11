import Proofs.BlsG1InSubgroup.X86CompareReplay
import Proofs.BlsG1Compress.X86PrefixTrace
import Proofs.Poly1305.X86MacStart

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append dataAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots returnCode popInstruction pop_step restoreSlot
  release_step releaseFrame)
open Crypto.Poly1305.X86_64 (push_grants callerEnter move move_effect caller_enter_execution entered_caller_state)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents wrapper_events_append observe_agrees)
open Crypto.AES128CTR.X86_64 (observations caller_enter_public caller_return_public)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000

private theorem push_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Poly1305.X86_64.DataGrants a (slots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) s) :
    DataGrants a (slots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons _ _ ih => exact ⟨grants.1, ih _ grants.2⟩

theorem Invocation.capture_data {adx : Bool} {base : Val} (c : Invocation adx base) :
    DataGrants c.clipped captureCode c.cpu := by
  rw [captureCode, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_data _ _ (push_grants _ _ saveSlots c.live ?_), ⟨⟨[], rfl, by simp⟩, trivial⟩⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩⟩
  intro i fit j within aligned
  have small : i < 48 := fit
  have offset : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (ownedStack c.cpu).base + BitVec.ofNat 64 (2272 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ownedStack, fullStack, Crypto.BlsFp12Conjugate.slice, BitVec.add_zero,
      BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [offset]
  have valid : (ownedStack c.cpu).Valid :=
    Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
  exact c.stack_write _ (caller_region_contains_offset _ valid _ (by change _ < 2280; omega))

private theorem pop_data (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (separate : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (read : ∀ j < 8 * slots.length + 8, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      a.readable (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret,1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_, rfl, one_access a false (s.regs.get .rsp) 8
      (fun j h => read j (by simpa using h))⟩, trivial⟩
  | cons slot rest ih =>
    refine ⟨⟨_, rfl, one_access a false (s.regs.get .rsp) 8
      (fun j h => read j (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih _ (by exact live) (fun x h => separate x (List.mem_cons_of_mem _ h))
    intro j fit
    have stack : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (separate slot List.mem_cons_self), Regs.get_set_same]
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact read _ (by simp; omega)

theorem Invocation.release_data {adx : Bool} {base : Val} (c : Invocation adx base)
    (s : Cpu) (live : s.ms = none) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64) :
    DataGrants c.clipped releaseCode s := by
  unfold releaseCode returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_data _ _ returnSlots (by exact live) (by decide +kernel)
  intro j fit
  have within : j < 56 := fit
  have address : (releaseFrame s 344#64 7).regs.get .rsp = c.cpu.regs.get .rsp - 48#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    bv_omega
  rw [address]
  by_cases saved : j < 48
  · have offset : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j =
        (ownedStack c.cpu).base + BitVec.ofNat 64 (2232 + j) := by
      simp only [ownedStack, fullStack, Crypto.BlsFp12Conjugate.slice, BitVec.add_zero, BitVec.ofNat_add]
      bv_omega
    rw [offset]
    have valid : (ownedStack c.cpu).Valid :=
      Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 2280 ≤ 2288; decide) (by decide)
    exact c.stack_read _ (caller_region_contains_offset _ valid _ (by change 2232 + j < 2280; omega))
  · have offset : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j =
        (callerLink c.cpu).base + BitVec.ofNat 64 (j-48) := by
      unfold callerLink
      have e : (j-48) + 48 = j := by omega
      rw [← e, BitVec.ofNat_add]
      bv_omega
    rw [offset]
    have valid : (callerLink c.cpu).Valid := by
      rw [caller_link_slice]
      exact Crypto.BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 2280 + 8 ≤ 2288; decide) (by decide)
    exact c.link_read _ (caller_region_contains_offset _ valid _ (by change j-48 < 8; omega))

theorem release_public_events {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents releaseCode s = wrapperEvents releaseCode t := by
  have shape (q : Cpu) : wrapperEvents releaseCode q = observations releaseCode q := by
    apply observe_agrees
    intro i h v
    have kind : i ∈ [⟨.bin .add .q (.reg .rsp) (.imm 344#64),7⟩,popInstruction (.r15,2),
      popInstruction (.r14,2),popInstruction (.r13,2),popInstruction (.r12,2),
      popInstruction (.rbp,1),popInstruction (.rbx,1),⟨.ret,1⟩] := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [shape,shape]
  exact caller_return_public 344#64 7 pc stack ls lt

theorem capture_public_events {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents captureCode s = wrapperEvents captureCode t := by
  have shape (q : Cpu) : wrapperEvents (callerEnter 344#64 7) q = observations (callerEnter 344#64 7) q := by
    apply observe_agrees
    intro i h v
    have kind : i ∈ [⟨.push .q (.reg .rbx),1⟩,⟨.push .q (.reg .rbp),1⟩,
      ⟨.push .q (.reg .r12),2⟩,⟨.push .q (.reg .r13),2⟩,⟨.push .q (.reg .r14),2⟩,
      ⟨.push .q (.reg .r15),2⟩,⟨.bin .sub .q (.reg .rsp) (.imm 344#64),7⟩] := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have tail (q : Cpu) (live : q.ms = none) :
      wrapperEvents [move .rbx .rdi, move .rbp .rsi] (execute (callerEnter 344#64 7) q) =
      [(q.rip + 17#64,move .rbx .rdi,[]),(q.rip + 20#64, move .rbp .rsi,[])] := by
    rw [caller_enter_execution _ _ _ live]
    obtain ⟨running, pc, _, _⟩ := entered_caller_state q 344#64 7
    change [( (Crypto.Poly1305.X86_64.enteredCaller q 344#64 7).rip,move .rbx .rdi,[]),
      ((step (move .rbx .rdi) (Crypto.Poly1305.X86_64.enteredCaller q 344#64 7)).rip,move .rbp .rsi,[])] = _
    rw [move_effect _ _ _ (running.trans live), pc, BitVec.add_assoc]
    rfl
  rw [captureCode, wrapper_events_append, wrapper_events_append, shape, shape,
    caller_enter_public _ _ pc stack ls lt, tail s ls, tail t lt, pc]

#print axioms Invocation.capture_data
#print axioms Invocation.release_data
#print axioms capture_public_events
#print axioms release_public_events

end Crypto.BlsG1InSubgroup.X86_64
