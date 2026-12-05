import Proofs.BlsFp12CyclotomicSquare.X86Arguments
import Proofs.BlsFp12CyclotomicSquare.X86Invocation

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_read64)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_leave_execution)
open Crypto.HMACSHA256.X86_64
  (saveSlots saveRegister returnSlots returnCode popInstruction pop_step restoreSlot releaseFrame release_step
    pushedMemory savedBase restoredState frame_saved_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def parentSpill (s : Cpu) : Region := slice (stack s) 1096 48

set_option maxRecDepth 10000 in
theorem frame_base (s : Cpu) : (parentSpill s).base = savedBase s := by
  change s.regs.get .rsp - 1144#64 + 1096#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem parent_valid {base : Val} (c : Invocation base) : (parentSpill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 1096 + 48 ≤ 1144; decide) (by decide)

theorem inside_parent {base : Val} (c : Invocation base) {p : Val} :
    (parentSpill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 1096 + 48 ≤ 1144; decide) (by decide) _

def spillMemory (s : Cpu) : Arm64.Memory := byteView (pushedMemory s 6)

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      X86.canonical p = true ∧ a.writable p) :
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
      X86.canonical (s.regs.get .rsp + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, X86.canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      X86.canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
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

theorem prepare_grants {base : Val} (c : Invocation base) : DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stack c.cpu).base + BitVec.ofNat 64 (1136 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stack, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 1144; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

set_option maxRecDepth 8240 in
set_option maxHeartbeats 3000000 in
theorem leave_grants {base : Val} (c : Invocation base) {q : Cpu} (live : q.ms = none)
    (stack : q.regs.get .rsp = (layout c.cpu).work) :
    DataGrants c.authority (returnCode 776#64 7) q := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants c.authority _ returnSlots (by exact live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame q 776#64 7).regs.get .rsp = (X86_64.stack c.cpu).base + 1096#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    change c.cpu.regs.get .rsp - 824#64 + 776#64 = c.cpu.regs.get .rsp - 1144#64 + 1096#64
    bv_omega
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 1096 = 1096#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact c.readStack _ (caller_region_contains_offset _ c.stackValid _ (by change 1096 + i < 1144; omega))
  · have link : (X86_64.stack c.cpu).base + BitVec.ofNat 64 (1096 + i) =
        (link c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [X86_64.stack, link, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i - 48 < 8; omega))

end Crypto.BlsFp12CyclotomicSquare.X86_64
