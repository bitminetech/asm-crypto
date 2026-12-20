import Proofs.BlsFp2NegLegacy.X86Linked

namespace Crypto.BlsFp2NegLegacy.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (callerEnter execute_append)
open Crypto.HMACSHA256.X86_64
  (saveRegister returnSlots returnCode popInstruction pop_step restoreSlot releaseFrame release_step)

open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)

open Crypto.BlsFp2MulNr.X86_64 (temporary input output copy_prefix)
open Crypto.BlsFp2Add.ARM64 (fieldRegion)
open Crypto.BlsFp2Neg.X86_64 (argOffset)

abbrev Readable (a : Authority) (r : Crypto.Baseline.Region) :=
  ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev Writable (a : Authority) (r : Crypto.Baseline.Region) :=
  ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Grants (adx : Bool) (s : Cpu) (a : Authority) : Prop where
  source : Readable a (fieldRegion (input s))
  result : Writable a (fieldRegion (output s))
  stackRead : Readable a (stack s)
  stackWrite : Writable a (stack s)
  link : Readable a (outerLink s)
  constants : Readable a (block (pool adx s.rip))

variable {adx : Bool}

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1),
      canonical (s.regs.get .rsp + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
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

theorem prepare_grants (s : Cpu) (b : Boundary adx s) (a : Authority) (allowed : Grants adx s a) :
    DataGrants a enter s := by
  rw [enter, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ b.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stack s).base + BitVec.ofNat 64 (104 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact allowed.stackWrite _ (caller_region_contains_offset _ b.stackValid _
      (by change 104 - i + j < 112; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    DataGrants a copyWord s := by
  simp only [copyWord, DataGrants]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within

set_option maxRecDepth 12000 in
theorem copying_grants {s u : Cpu} (b : Boundary adx s) {a : Authority} (allowed : Grants adx s a)
    {high : Bool} (ready : Ready adx s high u) (n : Nat) (fits : n ≤ 6) :
    DataGrants a (List.replicate n copyWord).flatten (execute (setupCopy high) u) := by
  obtain ⟨other, h⟩ := ready.args
  let v := execute (setupCopy high) u
  obtain ⟨source, target, _, _, running, _⟩ := start_copy high u h.live
  have sv : src v = operand high u := source
  have dv : dst v = u.regs.get .rsp := target
  induction n with
  | zero => trivial
  | succ n ih =>
    have effect := copy_prefix v running (by rw [dv]; exact h.scratch)
      (by rw [sv]; exact h.input) (.inr (by rw [dv, sv]; exact h.separate)) n (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      data_grants_append]
    refine ⟨ih (by omega), word_grants _ a effect.live ?_ ?_⟩
    · intro i within
      rw [effect.source, sv, operand, ready.src, BitVec.add_assoc, ← BitVec.ofNat_add]
      cases high
      · rw [show argOffset false = 0#64 from rfl, BitVec.add_zero]
        exact allowed.source _ (caller_region_contains_offset _ b.input _ (by change 8*n+i < 96; omega))
      · rw [show argOffset true = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact allowed.source _ (caller_region_contains_offset _ b.input _ (by change 48+(8*n+i) < 96; omega))
    · intro i within
      rw [effect.target, dv, ready.sp, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply allowed.stackWrite
      apply slice_inside _ 8 48 b.stackValid (by change 8+48 ≤ 112; decide) (by decide)
      rw [scratch_eq]
      exact caller_region_contains_offset _ b.scratch _ (by change 8*n+i < 48; omega)

theorem phase_grants {s u : Cpu} (b : Boundary adx s) {a : Authority} (allowed : Grants adx s a)
    {high : Bool} (ready : Ready adx s high u) : DataGrants a (prepare high) u := by
  rw [prepare_split, data_grants_append, data_grants_append]
  exact ⟨⟨⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, copying_grants b allowed ready 6 (by decide)⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

attribute [local irreducible] finished

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem leave_grants (s : Cpu) (b : Boundary adx s) (a : Authority) (allowed : Grants adx s a)
    (done : Body adx s) :
    DataGrants a (returnCode 56#64 4) (finished adx s) := by
  have stackAfter := done.stack
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ done.live]
  apply pop_grants a _ returnSlots (by exact done.live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame (finished adx s) 56#64 4).regs.get .rsp = (stack s).base + 64#64 := by
    rw [releaseFrame, Regs.get_set_same, stackAfter]
    simp [stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact allowed.stackRead _ (caller_region_contains_offset _ b.stackValid _ (by change 64 + i < 112; omega))
  · have link : (stack s).base + BitVec.ofNat 64 (64 + i) =
        (outerLink s).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, outerLink, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact allowed.link _ (caller_region_contains_offset _ b.linkValid _ (by change i - 48 < 8; omega))

end Crypto.BlsFp2NegLegacy.X86_64
