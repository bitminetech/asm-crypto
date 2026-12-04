import Proofs.BlsFp2Add.X86Replay

namespace Crypto.BlsFp2Add.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (CodeAuthority callerEnter)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses saveSlots saveRegister returnCode returnSlots
  popInstruction restoreSlot pop_step releaseFrame release_step)
open Crypto.Keccak256 (byteLength)

abbrev Readable (a : Authority) (r : Region) :=
  ∀ p, r.Contains p → canonical p = true ∧ a.readable p

abbrev Writable (a : Authority) (r : Region) :=
  ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Grants (s : Cpu) (a : Authority) : Prop where
  left : Readable a (left s)
  right : Readable a (right s)
  pool : Readable a (modulusTable s)
  stackRead : Readable a (scratch s)
  stackWrite : Writable a (scratch s)
  resultWrite : Writable a (destination s)
  resultRead : Readable a (destination s)
  outer : Readable a (outerLink s)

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

private theorem setup_quiet (a : Authority) (s : Cpu) (high : Bool) :
    DataGrants a (args high) s := by
  cases high <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

private theorem saved_quiet (a : Authority) (s : Cpu) :
    DataGrants a keepPointers s :=
  ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem enter_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a) :
    DataGrants a enter s := by
  simp only [enter, List.append_assoc, data_grants_append]
  refine ⟨?_, saved_quiet _ _, setup_quiet _ _ _⟩
  rw [callerEnter, data_grants_append]
  refine ⟨push_grants _ _ _ b.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro i fits j byte _
  have offset : i < 48 := fits
  have address : s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (scratch s).base + BitVec.ofNat 64 (56 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [scratch, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [address]
  exact allowed.stackWrite _ (caller_region_contains_offset _ b.scratchValid _ (by change 56 - i + j < 64; omega))

theorem upper_grants (a : Authority) (s : Cpu) : DataGrants a (args true) s := setup_quiet a s true

attribute [local irreducible] highReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem leave_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a) :
    DataGrants a (returnCode 8#64 4) (highReturn s) := by
  have high := upper_effect s b
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ high.live]
  apply pop_grants a _ returnSlots (by exact high.live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame (highReturn s) 8#64 4).regs.get .rsp = (scratch s).base + 16#64 := by
    rw [releaseFrame, Regs.get_set_same, high.stack]
    simp [scratch, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact allowed.stackRead _ (caller_region_contains_offset _ b.scratchValid _ (by change 16 + i < 64; omega))
  · have link : (scratch s).base + BitVec.ofNat 64 (16 + i) =
        (outerLink s).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [scratch, outerLink, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact allowed.outer _ (caller_region_contains_offset _ b.returnValid _ (by change i - 48 < 8; omega))

private theorem coefficient_fit (high : Bool) {off : Nat} (fits : off < 48) :
    (if high then 48 else 0) + off < 96 := by cases high <;> simp <;> omega

theorem leaf_grants {s curr : Cpu} {a : Authority} (b : Boundary s) (allowed : Grants s a)
    (placed : Placed s curr a) (high : Bool)
    (leftPtr : curr.regs.get .rsi = (left s).base + argOffset high)
    (rightPtr : curr.regs.get .rdx = (right s).base + argOffset high)
    (out : curr.regs.get .rdi = (destination s).base + argOffset high)
    (sp : curr.regs.get .rsp = (scratch s).base) :
    Crypto.BlsFpAdd.X86_64.Grants (calleeAddr s.rip) a 0 curr := by
  have shift : argOffset high = BitVec.ofNat 64 (if high then 48 else 0) := by cases high <;> rfl
  refine ⟨(placed.code .coefficient).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i fit
    rw [Crypto.BlsFpAdd.X86_64.inputAddr, leftPtr, shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allowed.left _ (caller_region_contains_offset _ b.leftValid _ (coefficient_fit high fit))
  · intro _ i fit
    rw [Crypto.BlsFpAdd.X86_64.rightAddr, rightPtr, shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allowed.right _ (caller_region_contains_offset _ b.rightValid _ (coefficient_fit high fit))
  · intro i fit
    exact allowed.pool _ (caller_region_contains_offset _ b.poolValid i fit)
  · intro i fit
    rw [Crypto.BlsFpAdd.X86_64.resultAddr, out, shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allowed.resultWrite _ (caller_region_contains_offset _ b.dstValid _ (coefficient_fit high fit))
  · intro i fit
    rw [Crypto.BlsFpAdd.X86_64.resultAddr, out, shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact allowed.resultRead _ (caller_region_contains_offset _ b.dstValid _ (coefficient_fit high fit))
  · intro i fit
    rw [Crypto.BlsFpAdd.X86_64.stackAddr, sp]
    exact allowed.stackRead _ (caller_region_contains_offset _ b.scratchValid _ (by change i < 64; omega))

theorem call_grants {s curr : Cpu} {a : Authority} (b : Boundary s) (allowed : Grants s a)
    (placed : Placed s curr a) (high : Bool)
    (pc : curr.rip = s.rip + BitVec.ofNat 64 (callOffset high))
    (sp : curr.regs.get .rsp = s.regs.get .rsp - 56#64) :
    PermittedAccesses a curr (callInstruction high) (callEvent high curr).2.2 := by
  constructor
  · rintro p ⟨i, hi, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (placed.code .wrapper).code
    cases high <;> change i < 5 at hi <;> change _ < 72 <;> simp [callOffset] <;> omega
  · intro data hit p within
    change data ∈ [⟨true, curr.regs.get .rsp - 8#64, 8⟩] at hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨i, fit, rfl⟩ := within
    change i < 8 at fit
    rw [sp, BitVec.sub_sub]
    exact allowed.stackWrite _ (caller_region_contains_offset _ b.scratchValid i (by change i < 64; omega))

end Crypto.BlsFp2Add.X86_64
