import Proofs.BlsFp6Add.X86Replay
import Proofs.BlsFp6Add.X86Serial
import Proofs.BlsFp2Add.X86Grants

namespace Crypto.BlsFp6Add.X86_64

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
  pool : Readable a (constants s)
  stackRead : Readable a (stack s)
  stackWrite : Writable a (stack s)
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

private theorem setup_quiet (a : Authority) (s : Cpu) (lane : Fin 3) :
    DataGrants a (args lane) s := by
  fin_cases lane <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

private theorem saved_quiet (a : Authority) (s : Cpu) :
    DataGrants a Crypto.BlsFp2Add.X86_64.keepPointers s :=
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
      (stack s).base + BitVec.ofNat 64 (120 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [stack, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [address]
  exact allowed.stackWrite _ (caller_region_contains_offset _ b.stackValid _ (by change 120 - i + j < 128; omega))

theorem argument_grants (a : Authority) (s : Cpu) (lane : Fin 3) :
    DataGrants a (args lane) s := setup_quiet a s lane

attribute [local irreducible] thirdReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem leave_grants (s : Cpu) (b : Boundary s) (a : Authority) (allowed : Grants s a) :
    DataGrants a (returnCode 8#64 4) (thirdReturned s) := by
  have high := (body_effect s b).1
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ high.live]
  apply pop_grants a _ returnSlots (by exact high.live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame (thirdReturned s) 8#64 4).regs.get .rsp = (stack s).base + 80#64 := by
    rw [releaseFrame, Regs.get_set_same, high.stack]
    simp [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact allowed.stackRead _ (caller_region_contains_offset _ b.stackValid _ (by change 80 + i < 128; omega))
  · have link : (stack s).base + BitVec.ofNat 64 (80 + i) =
        (outerLink s).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, outerLink, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact allowed.outer _ (caller_region_contains_offset _ b.outerLinkValid _ (by change i - 48 < 8; omega))

theorem child_grants {s curr : Cpu} {a : Authority} (b : Boundary s) (allowed : Grants s a)
    (lane : Fin 3) (ready : Ready s curr lane) :
    Crypto.BlsFp2Add.X86_64.Grants (called s.rip lane curr) a := by
  obtain ⟨dst, l, r, area, link, pool⟩ := child_addresses s curr lane ready
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l]
    exact fun p hit => allowed.left p (coefficient_in_full b.leftValid lane hit)
  · rw [r]
    exact fun p hit => allowed.right p (coefficient_in_full b.rightValid lane hit)
  · rw [pool]
    exact allowed.pool
  · rw [area]
    exact fun p hit => allowed.stackRead p (nested_in_stack s p (scratch_in_nested s p hit))
  · rw [area]
    exact fun p hit => allowed.stackWrite p (nested_in_stack s p (scratch_in_nested s p hit))
  · rw [dst]
    exact fun p hit => allowed.resultWrite p (coefficient_in_full b.dstValid lane hit)
  · rw [dst]
    exact fun p hit => allowed.resultRead p (coefficient_in_full b.dstValid lane hit)
  · rw [link]
    exact fun p hit => allowed.stackRead p (nested_in_stack s p (link_in_nested s b p hit))

theorem call_grants {s curr : Cpu} {a : Authority} (b : Boundary s) (allowed : Grants s a)
    (placed : Placed s curr a) (lane : Fin 3)
    (pc : curr.rip = s.rip + BitVec.ofNat 64 (callOffset lane))
    (sp : curr.regs.get .rsp = s.regs.get .rsp - 56#64) :
    PermittedAccesses a curr (callInstruction lane) (callEvent (.outer lane) curr).2.2 := by
  constructor
  · rintro p ⟨i, hi, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply (placed.code .wrapper).code
    fin_cases lane <;> change i < 5 at hi <;> change _ < 99 <;> simp [callOffset] <;> omega
  · intro data hit p within
    change data ∈ [⟨true, curr.regs.get .rsp - 8#64, 8⟩] at hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨i, fit, rfl⟩ := within
    change i < 8 at fit
    have push : curr.regs.get .rsp - 8#64 = (nestedLink s).base := by
      simp only [sp, nestedLink, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [push]
    apply allowed.stackWrite _
    apply nested_in_stack s _
    apply link_in_nested s b _
    exact caller_region_contains_offset _ (nested_link_valid s b) i fit

end Crypto.BlsFp6Add.X86_64
