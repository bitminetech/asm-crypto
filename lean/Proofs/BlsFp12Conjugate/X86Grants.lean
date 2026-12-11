import Proofs.BlsFp12Conjugate.X86Fragments

namespace Crypto.BlsFp12Conjugate.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (callerEnter execute_append)
open Crypto.HMACSHA256.X86_64
  (saveRegister returnSlots returnCode popInstruction pop_step restoreSlot releaseFrame release_step)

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

private theorem prepare_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a) :
    DataGrants a prepare s := by
  rw [prepare, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ b.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stack s).base + BitVec.ofNat 64 (184 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact allowed.stackWrite _ (caller_region_contains_offset _ b.stackValid _
      (by change 184 - i + j < 192; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩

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
private theorem copying_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a)
    (n : Nat) (fits : n ≤ 36) :
    DataGrants a (List.replicate n copyWord).flatten (execute prepare s) := by
  let start := execute prepare s
  have ent : Entry s start := entry s b.live
  have d : (copiedRegion (dst start) 36).Valid := ent.target ▸ low_valid b.outputValid
  have r : (copiedRegion (src start) 36).Valid := ent.source ▸ low_valid b.sourceValid
  have shares : dst start = src start ∨ (copiedRegion (dst start) 36).Disjoint (copiedRegion (src start) 36) := by
    rw [ent.target, ent.source]
    rcases (Or.inr b.separate) with same | apart
    · exact .inl same
    · exact .inr (fun addr hit => apart addr ⟨held_low hit.1, held_low hit.2⟩)
  induction n with
  | zero => trivial
  | succ n ih =>
    have effect := copy_prefix start ent.live d r shares n (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      data_grants_append]
    refine ⟨ih (by omega), word_grants _ a effect.live ?_ ?_⟩
    · intro i within
      rw [effect.source, ent.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact allowed.source _ (caller_region_contains_offset _ b.sourceValid _ (by
        change 8 * n + i < 576
        omega))
    · intro i within
      rw [effect.target, ent.target, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact allowed.output _ (caller_region_contains_offset _ b.outputValid _ (by
        change 8 * n + i < 576
        omega))

theorem prefix_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a) :
    DataGrants a beforeCall s := by
  rw [beforeCall, data_grants_append, data_grants_append]
  exact ⟨⟨prepare_grants s b a allowed, copying_grants s b a allowed 36 (by decide)⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

attribute [local irreducible] afterNeg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem leave_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a)
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    DataGrants a (returnCode 8#64 4) (afterNeg s) := by
  have stackAfter := after_stack s ready done
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ done.live]
  apply pop_grants a _ returnSlots (by exact done.live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame (afterNeg s) 8#64 4).regs.get .rsp = (stack s).base + 144#64 := by
    rw [releaseFrame, Regs.get_set_same, stackAfter]
    simp [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 144 = 144#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact allowed.stackRead _ (caller_region_contains_offset _ b.stackValid _ (by change 144 + i < 192; omega))
  · have link : (stack s).base + BitVec.ofNat 64 (144 + i) =
        (outerLink s).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, outerLink, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact allowed.link _ (caller_region_contains_offset _ b.linkValid _ (by change i - 48 < 8; omega))

end Crypto.BlsFp12Conjugate.X86_64
