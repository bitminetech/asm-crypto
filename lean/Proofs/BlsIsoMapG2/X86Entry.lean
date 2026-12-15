import Proofs.BlsIsoMapG2.X86Dispatch
import Proofs.BlsFp2Neg.X86Entry
import Proofs.HMACSHA256.X86Setup
import Proofs.Poly1305.X86BlockTail

namespace Crypto.BlsIsoMapG2.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state callerStack)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpMul.X86_64 (mov)

def captureState (s : Cpu) := execute enter s

structure Captured (s t : Cpu) : Prop where
  pointers : Pointers s t
  pc : t.rip = s.rip + 30#64
  mem : t.mem = pushedMemory s 6
  live : t.ms = none

private theorem step_lea_relative (s : Cpu) (d : GPR) (disp : Val) (live : s.ms = none) :
    step ⟨.lea .q d {ripRel := true, disp := disp}, 7⟩ s =
      { s with
        regs := s.regs.set d (s.rip + 7#64 + disp)
        rip := s.rip + 7#64 } := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : Cpu) (running : s.ms = none) : Captured s (captureState s) := by
  rw [captureState, enter, Crypto.Poly1305.X86_64.execute_append,
    caller_enter_execution _ _ _ running]
  let q := Crypto.Poly1305.X86_64.enteredCaller s 488#64 7
  obtain ⟨live, pc, regs, memory⟩ := entered_caller_state s 488#64 7
  change q.regs = s.regs.set .rsp (callerStack s 488#64) at regs
  have runningQ : q.ms = none := live.trans running
  change Captured s (step ⟨.lea .q .r12 {ripRel := true, disp := BitVec.ofInt 64 (x86CurveDelta - 30)}, 7⟩ (step (mov .rbp .rdi) (step (mov .rbx .rsi) q)))
  let moveState (x : Cpu) (d source : GPR) :=
    { x with regs := x.regs.set d (x.regs.get source), rip := x.rip + 3#64 }
  have eval (x : Cpu) (d source : GPR) (l : x.ms = none) :
      step (mov d source) x = moveState x d source :=
    Crypto.HMACSHA256.X86_64.move_reg x d source 3 l
  rw [eval q .rbx .rsi runningQ,
    eval (moveState q .rbx .rsi) .rbp .rdi runningQ,
    step_lea_relative (moveState (moveState q .rbx .rsi) .rbp .rdi) _ _ runningQ]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, memory, runningQ⟩
  · simp (config := {decide := true}) [moveState, layout, regs, pc, BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, pc, BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne]
    rw [pc]; simp only [BitVec.add_assoc]; rfl
  · simp (config := {decide := true}) [moveState, layout, regs, pc, BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) [moveState, layout, regs, callerStack, Regs.get_set_same, Regs.get_set_ne,
      BitVec.sub_sub]
  · change q.rip + 3#64 + 3#64 + 7#64 = _
    rw [pc]
    simp only [BitVec.add_assoc, show 10#64 + (7#64 + (3#64 + (3#64 + 7#64))) = 30#64 from rfl]

open Crypto.X86_64 (DataByte Event byteView byteView_read64)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_leave_execution)
open Crypto.HMACSHA256.X86_64
  (saveSlots saveRegister returnSlots returnCode popInstruction pop_step restoreSlot releaseFrame release_step
    savedBase)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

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

theorem prepare_grants {base : Val} (c : Invocation base) : DataGrants c.authority enter c.cpu := by
  rw [enter, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i fits j byte _
    have offset : i < 48 := fits
    have address : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (1696 - i + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [frame, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ (frame_valid c) _ (by change _ < 1704; omega))
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem leave_grants {base : Val} (c : Invocation base) {q : Cpu} (live : q.ms = none)
    (stack : q.regs.get .rsp = (layout c.cpu).workBase) :
    DataGrants c.authority (returnCode 488#64 7) q := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants c.authority _ returnSlots (by exact live) (by decide +kernel)
  intro i fits
  have limit : i < 56 := fits
  have sp : (releaseFrame q 488#64 7).regs.get .rsp = (X86_64.frame c.cpu).base + 1656#64 := by
    rw [releaseFrame, Regs.get_set_same, stack]
    change c.cpu.regs.get .rsp - 536#64 + 488#64 = c.cpu.regs.get .rsp - 1704#64 + 1656#64
    bv_omega
  rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 1656 = 1656#64 from rfl, ← BitVec.ofNat_add]
  by_cases spill : i < 48
  · exact c.readStack _ (caller_region_contains_offset _ (frame_valid c) _ (by change 1656 + i < 1704; omega))
  · have link : (X86_64.frame c.cpu).base + BitVec.ofNat 64 (1656 + i) =
        (incoming c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      apply BitVec.eq_of_toNat_eq
      simp only [X86_64.frame, incoming, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [link]
    exact c.readIncoming _ (caller_region_contains_offset _ c.incomingValid _ (by change i - 48 < 8; omega))

open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.P256.ModAdd.X86_64 (fragment_replay)

theorem entry_replay {base : Val} (c : Invocation base) :
    ∃ events, Replay decoder selectedInstructions c.cpu.rip c.authority c.cpu enter events (captureState c.cpu) := by
  obtain ⟨events, path⟩ := fragment_replay fragments.1 (by simp [Image.address]) (c.codeLoaded .wrapper)
    (c.codeRights .wrapper) (prepare_grants c) (capture_effect _ c.live).live
  exact ⟨events, wrapper_replay path (by decide +kernel)⟩

end Crypto.BlsIsoMapG2.X86_64
