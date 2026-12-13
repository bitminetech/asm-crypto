import Proofs.BlsFp2MulStandard.X86Layout
import Proofs.BlsFp2MulStandard.X86ChildMemory

namespace Crypto.BlsFp2MulStandard.X86_64

open Crypto.BlsFp2SquareStandard.X86_64 (wrapper_observation)
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_read64)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_leave_execution)
open Crypto.HMACSHA256.X86_64
  (saveSlots saveRegister returnSlots returnCode popInstruction pop_step restoreSlot releaseFrame release_step
    pushedMemory savedBase restoredState frame_saved_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def parentSpill (s : Cpu) : Region := slice (stackRegion s) 264 48

theorem frame_base (s : Cpu) : (parentSpill s).base = savedBase s := by
  change s.regs.get .rsp - 312#64 + 264#64 = s.regs.get .rsp - 48#64
  bv_omega

theorem parent_valid {sha : Bool} {base : Val} (c : Invocation sha base) : (parentSpill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 264 + 48 ≤ 312; decide) (by decide)

theorem inside_parent {sha : Bool} {base : Val} (c : Invocation sha base) {p : Val} :
    (parentSpill c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 264 + 48 ≤ 312; decide) (by decide) _

def spillMemory (s : Cpu) : Arm64.Memory := byteView (pushedMemory s 6)

theorem capture_memory (s : Cpu) (live : s.ms = none) :
    byteView (captured s).mem = spillMemory s := by
  rw [capture_effect s live]
  exact congrArg byteView (entered_caller_state s 200#64 7).2.2.2

theorem capture_live (s : Cpu) (live : s.ms = none) : (captured s).ms = none := by
  rw [capture_effect s live]
  exact (entered_caller_state s 200#64 7).1.trans live

theorem capture_pc (s : Cpu) (live : s.ms = none) : (captured s).rip = s.rip + 26#64 := by
  rw [capture_effect s live]
  rfl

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

theorem prepare_grants {sha : Bool} {base : Val} (c : Invocation sha base) : DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (304 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stackRegion, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 312; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem enter_wrapper {sha : Bool} {base : Val} (c : Invocation sha base) :
    Path sha c.cpu c.authority c.cpu (observations capture c.cpu) (execute capture c.cpu) := by
  obtain ⟨events, replay, run⟩ := wrapper_fragment c.placed (wrapper_fragments sha).1.1
    (by simp) (prepare_grants c) rfl (capture_live _ c.live)
  rw [wrapper_observation replay (wrapper_fragments sha).1.2] at run
  exact run

theorem leave_grants {sha : Bool} {base : Val} (c : Invocation sha base) {q : Cpu} (live : q.ms = none)
    (stack : q.regs.get .rsp = (layout c.cpu).work) :
    DataGrants c.authority (returnCode 200#64 7) q := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants c.authority _ returnSlots (by exact live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame q 200#64 7).regs.get .rsp = (stackRegion c.cpu).base + 264#64 := by
    rw [releaseFrame, Regs.get_set_same, stack, scratch_offset, BitVec.add_assoc]
    rfl
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 264 = 264#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact c.readStack _ (caller_region_contains_offset _ c.stackValid _ (by change 264 + i < 312; omega))
  · have link : (stackRegion c.cpu).base + BitVec.ofNat 64 (264 + i) =
        (linkRegion c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [stackRegion, linkRegion, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i - 48 < 8; omega))

end Crypto.BlsFp2MulStandard.X86_64
