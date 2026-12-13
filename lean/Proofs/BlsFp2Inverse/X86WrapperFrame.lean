import Proofs.BlsFp2Inverse.X86Operands

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append callerEnter)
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

theorem prepare_grants {base : Val} (c : Invocation fast base) : DataGrants c.authority enter c.cpu := by
  rw [enter, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (1152 - i + j) := by
      have sum : 1152 - i + (i + 8) = 1160 := by omega
      have bvsum := congrArg (BitVec.ofNat 64) sum
      rw [BitVec.ofNat_add] at bvsum
      change _ = c.cpu.regs.get .rsp - 1160#64 + _
      rw [BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ (frame_valid c) _ (by change _ < 1160; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

theorem enter_wrapper {base : Val} (c : Invocation fast base) :
    ∃ events, LinkedReplay (family fast base) c.authority c.cpu events (execute enter c.cpu) := by
  obtain ⟨events, _, path⟩ := wrapper_fragment enter_fragment
    (by simpa using c.pc) (c.loadedCode .wrapper) (c.codeRights .wrapper) (prepare_grants c)
    (enter_effect c.cpu c.live).live
  exact ⟨events, path⟩

theorem leave_grants {base : Val} (c : Invocation fast base) {q : Cpu} (live : q.ms = none)
    (stack : q.regs.get .rsp = (layout c.cpu).temporary) :
    DataGrants c.authority (returnCode 104#64 4) q := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants c.authority _ returnSlots (by exact live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame q 104#64 4).regs.get .rsp = (frame c.cpu).base + 1112#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    change c.cpu.regs.get .rsp - 152#64 + 104#64 = c.cpu.regs.get .rsp - 1160#64 + 1112#64
    bv_omega
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 1112 = 1112#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact c.readStack _ (caller_region_contains_offset _ (frame_valid c) _ (by change 1112 + i < 1160; omega))
  · have link : (frame c.cpu).base + BitVec.ofNat 64 (1112 + i) =
        (incomingReturn c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [frame, stackBytes, Crypto.HMACSHA256.stackRegion, incomingReturn, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact c.readLink _ (caller_region_contains_offset _ c.linkValid _ (by change i - 48 < 8; omega))

end Crypto.BlsFp2Inverse.X86_64
