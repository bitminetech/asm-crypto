import Proofs.AES128CTR.X86WrapperRejectReplay
import Proofs.AES128CTR.X86CtrWrapper
import Proofs.Poly1305.X86MacStart
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta region_store_delta)
open Crypto.X86_64 (DataByte dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (savedBase saveSlots returnSlots returnCode popInstruction pop_step restoreSlot release_step releaseFrame)
open Crypto.Poly1305.X86_64 (Readable Writable callerEnter callerStack caller_enter_execution entered_caller_state push_grants
  move_effect loadWord load_word_effect immediate_effect)

def wrapperInputRegion (s : Cpu) (bytes : Nat) : Region := ⟨s.regs.get .rdx, bytes⟩
def wrapperOutputRegion (s : Cpu) (bytes : Nat) : Region := ⟨s.regs.get .rcx, bytes⟩
def wrapperFrameRegion (s : Cpu) : Region := ⟨wrapperStack s, 768⟩

structure WrapperEntryRegions (authority : Authority) (s : Cpu) (inputExtent outputExtent : Nat) : Prop where
  inputValid : (wrapperInputRegion s inputExtent).Valid
  outputValid : (wrapperOutputRegion s outputExtent).Valid
  frameValid : (wrapperFrameRegion s).Valid
  inputHeader : 24 ≤ inputExtent
  outputHeader : 8 ≤ outputExtent
  inputApart : (wrapperFrameRegion s).Disjoint (wrapperInputRegion s inputExtent)
  outputApart : (wrapperFrameRegion s).Disjoint (wrapperOutputRegion s outputExtent)
  inputRead : ∀ p, (wrapperInputRegion s inputExtent).Contains p → Readable authority p
  outputRead : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → Readable authority p
  stackRead : ∀ p, (wrapperFrameRegion s).Contains p → Readable authority p
  stackWrite : ∀ p, (wrapperFrameRegion s).Contains p → Writable authority p

theorem wrapper_header_read_of_regions {a : Authority} {s : Cpu} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions a s inputExtent outputExtent) : WrapperHeaderRead s := by
  have outside (p : Val) (h : ¬(wrapperFrameRegion s).Contains p) : 48 ≤ (p - savedBase s).toNat := by
    have around := caller_outside_delta _ r.frameValid p h
    rw [wrapper_saved_base]
    exact region_store_delta _ _ _ _ _ (by decide : 712 + 48 ≤ 768) around
  refine ⟨?_, ?_⟩
  · intro j
    let p := s.regs.get .rdx + 16#64 + BitVec.ofNat 64 j.val
    have included := caller_region_contains_offset _ r.inputValid (16 + j.val)
      (by change 16 + j.val < inputExtent; have := j.isLt; have := r.inputHeader; omega)
    have inside : (wrapperInputRegion s inputExtent).Contains p := by
      simpa only [wrapperInputRegion, BitVec.ofNat_add, ← BitVec.add_assoc] using included
    exact outside p (fun frame => r.inputApart p ⟨frame, inside⟩)
  · intro j
    let p := s.regs.get .rcx + BitVec.ofNat 64 j.val
    have inside : (wrapperOutputRegion s outputExtent).Contains p := caller_region_contains_offset _ r.outputValid j.val
      (by change j.val < outputExtent; have := j.isLt; have := r.outputHeader; omega)
    exact outside p (fun frame => r.outputApart p ⟨frame, inside⟩)

theorem wrapper_enter_data_of_regions {a : Authority} {s : Cpu} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions a s inputExtent outputExtent) (live : s.ms = none) :
    DataGrants a (callerEnter 712#64 7) s := by
  apply DataGrants.of_scalar (by decide +kernel)
  rw [callerEnter, Crypto.Poly1305.X86_64.data_grants_append]
  refine ⟨push_grants _ _ _ live ?_, ⟨⟨[], rfl, by simp⟩, True.intro⟩⟩
  intro i hi j hj _
  have small : i < 48 := hi
  have dst : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (wrapperFrameRegion s).base + BitVec.ofNat 64 (752 - i + j) := by
    change s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      s.regs.get .rsp - 48#64 - 712#64 + BitVec.ofNat 64 (752 - i + j)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.sub_sub]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [dst]
  exact r.stackWrite _ (caller_region_contains_offset _ r.frameValid _ (by change 752 - i + j < 768; omega))

set_option maxRecDepth 8192 in
private theorem wrapper_read_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (input : ∀ i < 8, Readable a (s.regs.get .rdx + 16#64 + BitVec.ofNat 64 i))
    (output : ∀ i < 8, Readable a (s.regs.get .rcx + BitVec.ofNat 64 i)) :
    DataGrants a wrapperReadCode s := by
  have grant (p : Val) (allowed : ∀ i < 8, Readable a (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (present : ev ∈ [⟨false, p, 8⟩]) (b : Val) (hit : DataByte ev b) :
      canonical b = true ∧ (if ev.write then a.writable b else a.readable b) := by
    obtain rfl := List.mem_singleton.mp present
    obtain ⟨i, hi, rfl⟩ := hit
    exact allowed i hi
  simp only [wrapperReadCode, DataGrants]
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨_, ?_, grant _ input⟩, ⟨_, ?_, grant _ output⟩, True.intro⟩
  all_goals
    rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live),
      move_effect _ .r12 .rdx (by exact live), move_effect _ .r13 .rcx (by exact live),
      immediate_effect _ .rax 1#64 rfl (by exact live)]
  · simp (config := {decide := true}) [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      loadWord, fromReg, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, BitVec.add_comm]
  · rw [load_word_effect _ .r14 .r12 16#64 5 (by exact live)]
    simp (config := {decide := true}) [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      loadWord, fromReg, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, BitVec.add_comm]

set_option maxRecDepth 8192 in
theorem wrapper_entry_grants_of_regions {a : Authority} {s : Cpu} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions a s inputExtent outputExtent) (live : s.ms = none) : WrapperEntryGrants a s := by
  let opened := wrapperEnter s
  have prep : opened = Crypto.Poly1305.X86_64.enteredCaller s 712#64 7 := caller_enter_execution s 712#64 7 live
  obtain ⟨status, _, regs, _⟩ := entered_caller_state s 712#64 7
  have openedLive : opened.ms = none := (congrArg Cpu.ms prep).trans (status.trans live)
  have openedRegs : opened.regs = s.regs.set .rsp (wrapperStack s) := (congrArg Cpu.regs prep).trans regs
  have data : DataGrants a wrapperReadCode opened := by
    apply wrapper_read_data _ _ openedLive
    · intro i hi
      rw [openedRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact r.inputRead _ (caller_region_contains_offset _ r.inputValid _ (by change 16 + i < inputExtent; have := r.inputHeader; omega))
    · intro i hi
      rw [openedRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rcx)]
      exact r.outputRead _ (caller_region_contains_offset _ r.outputValid _ (by change i < outputExtent; have := r.outputHeader; omega))
  exact ⟨wrapper_header_read_of_regions r, wrapper_enter_data_of_regions r live, data⟩

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1), Readable a (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, Readable a (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨i, hi, rfl⟩ := hit
    exact fits i hi
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simpa using hi))⟩, True.intro⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

set_option maxRecDepth 8192 in
theorem wrapper_epilogue_data_of_regions {a : Authority} {s ready : Cpu} {inputExtent outputExtent : Nat}
    (r : WrapperEntryRegions a s inputExtent outputExtent) (live : ready.ms = none)
    (stack : ready.regs.get .rsp = wrapperStack s) : DataGrants a (returnCode 712#64 7) ready := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  have preserve : ∀ slot ∈ returnSlots, slot.1 ≠ .rsp := by decide +kernel
  apply pop_grants a _ returnSlots (by exact live) preserve
  intro i hi
  have saved : (releaseFrame ready 712#64 7).regs.get .rsp = (wrapperFrameRegion s).base + 712#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    rfl
  rw [saved, BitVec.add_assoc, ← show BitVec.ofNat 64 712 = 712#64 from rfl, ← BitVec.ofNat_add]
  exact r.stackRead _ (caller_region_contains_offset _ r.frameValid _ (by change 712 + i < 768; exact Nat.add_lt_add_left hi 712))

theorem wrapper_reject_replay_of_regions (base : Val) (s : Cpu) (a : Authority) {inputExtent outputExtent : Nat}
    (regions : WrapperEntryRegions a s inputExtent outputExtent) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (target : canonical (wrapperPC base 0x6f) = true) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (wrapperRejectEvents s) (executeCtrReject s) ∧
      (wrapperRejectEvents s).length = (if (wrapperOutputCapacity s).toNat < 24 then 24 else 26) ∧
      WrapperRejectionResult s (executeCtrReject s) := by
  have rights := wrapper_entry_grants_of_regions regions live
  have guard := (wrapper_guard_effect base s live pc rights.fields target).1
  obtain ⟨replay, count, status, sp, returned, registers, frame⟩ :=
    wrapper_reject_observed base s a rights live pc target link short code entry
      (wrapper_epilogue_data_of_regions regions guard.live guard.stack)
  have running := (wrapper_reject_effect base s live pc rights.fields target link short).2.2.2.1
  exact ⟨replay, count, status, sp, returned, registers, frame, running⟩

end Crypto.AES128CTR.X86_64
