import Proofs.Ed25519Sign.ARM64Schedule
import Proofs.Ed25519PublicKey.ARM64CallerSaveTrace

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (enter_caller fragment_replay reserveLocals Replay localInstruction)
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice_valid readGrant_slice writeGrant_slice)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem savedRegister writeWords_word decodedEvents decodedEvents_length)

def entered (s : State) := runDecoded save s

private theorem frameGrant (s : State) (stack : HashStack s.sp s.mem) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  let frame := Crypto.HMACSHA256.regionSlice (localFrame s.sp) 1696 96
  have frameEq : frame = ⟨s.sp - 96#64, 96⟩ := by
    unfold frame localFrame
    exact stackRegion_slice _ _ _ _ (by decide)
  have stackValid := stackRegion_valid s.sp 1792 stack.space
  have frameValid : frame.Valid := regionSlice_valid _ _ _ stackValid (by decide : 1696 + 96 ≤ 1792)
  have write : ∀ p, frame.Contains p → s.mem.canWrite p 1 = true :=
    writeGrant_slice _ _ _ _ stackValid (by decide : 1696 + 96 ≤ 1792) stack.writable
  have grant := caller_region_write s.mem frame frameValid write (8 * i.val) 8
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  rw [frameEq] at grant
  exact grant

private theorem frameAligned (s : State) (stack : HashStack s.sp s.mem) :
    (s.sp - 96#64) &&& 15#64 = 0#64 :=
  Crypto.Ed25519.PublicKey.ARM64.subAligned _ 96 (by have := stack.space; omega) (by decide) stack.aligned

theorem entry_effect (s : State) (stack : HashStack s.sp s.mem) :
    (entered s).sp = s.sp - 576#64 ∧
    (entered s).pc = s.pc + 32#64 ∧
    (entered s).status = s.status ∧
    (entered s).mem = frameMem s 96#64 ∧
    (entered s).readReg64 .x0 = s.readReg64 .x0 ∧
    (entered s).readReg64 .x1 = s.readReg64 .x1 ∧
    (entered s).readReg64 .x2 = s.readReg64 .x2 := by
  have effect : entered s = reserveLocals (enteredState s 96#64) 480#12 :=
    enter_caller _ _ (beq_iff_eq.mpr stack.aligned) (frameAligned s stack) (frameGrant s stack)
  rw [effect]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · change s.sp - 96#64 - 480#64 = _
    rw [BitVec.sub_sub]
    rfl
  · change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl

private theorem replayEvents {p s out code events} (path : Replay p s code events out) :
    events = decodedEvents code s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => simp only [decodedEvents, ih, Crypto.ChaCha20.ARM64.execute]

theorem entry_trace_pair {base : BitVec 64} {s t : State}
    (pcS : s.pc = base) (pcT : t.pc = base) (sameSP : s.sp = t.sp)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (stackS : HashStack s.sp s.mem) (stackT : HashStack t.sp t.mem) :
    ∃ events, Replay (program base) s save events (entered s) ∧
      Replay (program base) t save events (entered t) ∧ events.length = 8 := by
  have readyS := (entry_effect s stackS).2.2.1.trans liveS
  have readyT := (entry_effect t stackT).2.2.1.trans liveT
  obtain ⟨eventsS, runS⟩ := fragment_replay frame_decodes.1 (by simpa using pcS) codeS readyS
  obtain ⟨eventsT, runT⟩ := fragment_replay frame_decodes.1 (by simpa using pcT) codeT readyT
  have matched := Crypto.Ed25519.PublicKey.ARM64.callerEnter_tracePublic 480#12
    (pcS.trans pcT.symm) sameSP (beq_iff_eq.mpr stackS.aligned) (beq_iff_eq.mpr stackT.aligned)
    (frameAligned s stackS) (frameAligned t stackT) (frameGrant s stackS) (frameGrant t stackT)
  have same : eventsS = eventsT := by rw [replayEvents runS, replayEvents runT]; exact matched
  exact ⟨eventsS, runS, same ▸ runT, runS.event_count⟩

open Crypto.HMACSHA256.ARM64 (decodedEvents_append frameEnterEvents saveCode save_code_events enter_code)

def entryTrace (base sp : BitVec 64) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++ [⟨base + 28#64, base + 32#64, sp - 96#64, sp - 576#64, []⟩]

theorem entry_trace (s : State) (stack : HashStack s.sp s.mem) :
    decodedEvents save s = entryTrace s.pc s.sp := by
  have aligned := beq_iff_eq.mpr stack.aligned
  have body := frameAligned s stack
  have grants := frameGrant s stack
  change decodedEvents (saveCode 96#64 ++ _) s = _
  rw [decodedEvents_append, save_code_events _ _ aligned body grants, enter_code _ _ aligned body grants]
  change frameEnterEvents s.pc s.sp 96#64 ++
    [instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 480#12) (enteredState s 96#64)] = _
  unfold entryTrace
  congr 2
  change InstructionObservation.mk (s.pc + 28#64)
    (Crypto.ChaCha20.ARM64.execute (Crypto.Poly1305.ARM64.subImm .sp .sp 480#12) (enteredState s 96#64)).pc
    (s.sp - 96#64)
    (Crypto.ChaCha20.ARM64.execute (Crypto.Poly1305.ARM64.subImm .sp .sp 480#12) (enteredState s 96#64)).sp [] = _
  rw [Crypto.Poly1305.ARM64.reserve_locals]
  change InstructionObservation.mk (s.pc + 28#64) (s.pc + 28#64 + 4#64)
    (s.sp - 96#64) (s.sp - 96#64 - 480#64) [] = _
  rw [BitVec.add_assoc, BitVec.sub_sub]
  rfl

set_option maxHeartbeats 3000000 in
private theorem frame_trace_index (base sp : BitVec 64) (i : Fin 8) :
    let event := (entryTrace base sp)[i.val]'(by change i.val < 8; exact i.isLt)
    event.pc = base + BitVec.ofNat 64 (4 * i.val) ∧
    ∀ access ∈ event.accesses, ∃ j < 12,
      access.address = sp - 96#64 + BitVec.ofNat 64 (8 * j) ∧ access.bytes = 8 ∧ access.write = true := by
  fin_cases i
  all_goals
    constructor
    · first
      | change base = base + 0#64; exact (BitVec.add_zero base).symm
      | rfl
      | change base + 8#64 + 4#64 = base + 12#64; simp only [BitVec.add_assoc] <;> rfl
      | change base + 8#64 + 4#64 + 4#64 = base + 16#64; simp only [BitVec.add_assoc] <;> rfl
      | change base + 8#64 + 4#64 + 4#64 + 4#64 = base + 20#64; simp only [BitVec.add_assoc] <;> rfl
      | change base + 8#64 + 4#64 + 4#64 + 4#64 + 4#64 = base + 24#64; simp only [BitVec.add_assoc] <;> rfl
    · intro access hit
      first
        | exact False.elim (List.not_mem_nil hit)
        | have hit : access ∈ [_, _] := hit
          rcases List.mem_cons.mp hit with l | second
          · rw [l]
            first
              | exact ⟨0, by decide, (BitVec.add_zero _).symm, rfl, rfl⟩
              | refine ⟨2, by decide, ?_, rfl, rfl⟩; rfl
              | refine ⟨4, by decide, ?_, rfl, rfl⟩; rfl
              | refine ⟨6, by decide, ?_, rfl, rfl⟩; rfl
              | refine ⟨8, by decide, ?_, rfl, rfl⟩; rfl
              | refine ⟨10, by decide, ?_, rfl, rfl⟩; rfl
          · rw [List.mem_singleton.mp second]
            first
              | refine ⟨1, by decide, ?_, rfl, rfl⟩; first | rfl | exact BitVec.add_assoc _ _ _
              | refine ⟨3, by decide, ?_, rfl, rfl⟩; first | rfl | exact BitVec.add_assoc _ _ _
              | refine ⟨5, by decide, ?_, rfl, rfl⟩; first | rfl | exact BitVec.add_assoc _ _ _
              | refine ⟨7, by decide, ?_, rfl, rfl⟩; first | rfl | exact BitVec.add_assoc _ _ _
              | refine ⟨9, by decide, ?_, rfl, rfl⟩; first | rfl | exact BitVec.add_assoc _ _ _
              | refine ⟨11, by decide, ?_, rfl, rfl⟩; first | rfl | exact BitVec.add_assoc _ _ _

private theorem frame_trace_sites (base sp : BitVec 64) (e : InstructionObservation)
    (seen : e ∈ entryTrace base sp) :
    (∃ i < 8, e.pc = base + BitVec.ofNat 64 (4 * i)) ∧
      ∀ access ∈ e.accesses, ∃ i < 12,
        access.address = sp - 96#64 + BitVec.ofNat 64 (8 * i) ∧ access.bytes = 8 ∧ access.write = true := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp seen
  rw [← eq]
  exact ⟨⟨i, hi, (frame_trace_index base sp ⟨i, hi⟩).1⟩, (frame_trace_index base sp ⟨i, hi⟩).2⟩

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside)

private theorem replayLocal {base s out code events}
    (path : Replay (program base) s code events out)
    (allowed : code.all localInstruction = true) : LinkedExecution (rootImage base) s events out := by
  induction path with
  | nil state live => exact .nil state live
  | step live listed fetched _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (routine := ()) (.localStep allowed.1) live listed fetched (ih allowed.2)

set_option maxRecDepth 8000 in
private theorem entryOwned {scope : BorrowScope} {base sp : BitVec 64}
    (space : 1792 ≤ sp.toNat)
    (text : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i))
    (stack : ∀ p, (localFrame sp).Contains p → scope.exclusive p)
    (e : InstructionObservation) (seen : e ∈ entryTrace base sp) :
    CallAccess scope (observedAccessEvent e) := by
  obtain ⟨⟨i, iBound, site⟩, touches⟩ := frame_trace_sites base sp e seen
  have frameEq := stackRegion_slice sp 1792 1696 96 (by decide)
  have rootValid := stackRegion_valid sp 1792 space
  have savedValid := regionSlice_valid _ 1696 96 rootValid (by change 1696 + 96 ≤ 1792; decide)
  refine ⟨?_, ?_, fun _ no => no, fun _ no => no⟩
  · rintro p (⟨j, jBound, rfl⟩ | ⟨a, reached, reading, _⟩)
    · rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact text _ (by omega)
    · rw [(touches a reached).choose_spec.2.2.2] at reading
      contradiction
  · rintro p ⟨a, reached, _, j, jBound, rfl⟩
    obtain ⟨k, kBound, addr, size, _⟩ := touches a reached
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply stack _
    have inside := caller_region_contains_offset _ savedValid (8 * k + j) (by
      change 8 * k + j < 96
      rw [size] at jBound
      omega)
    apply regionSlice_inside _ 1696 96 rootValid (by change 1696 + 96 ≤ 1792; decide)
    rw [congrArg Region.base frameEq] at inside
    exact inside

set_option maxHeartbeats 1400000 in
theorem entry_scheduled {scope : BorrowScope} {base : BitVec 64} {s : State}
    (entry : s.pc = base) (live : s.status = .Running)
    (code : (program base).CodeLoaded s.mem) (stack : HashStack s.sp s.mem)
    (text : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i))
    (privateStack : ∀ p, (localFrame s.sp).Contains p → scope.exclusive p)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ (entryTrace base s.sp) ⟨out, fpcr⟩) ∧
      CPUProjection out = CPUProjection (entered s) ∧
      SameCellsOn scope.protected (frameMem s 96#64) out.mem := by
  have effect := entry_effect s stack
  obtain ⟨events, run⟩ := fragment_replay frame_decodes.1 (by simpa using entry) code (effect.2.2.1.trans live)
  have eventsEq : events = entryTrace base s.sp := by rw [replayEvents run, entry_trace s stack, entry]
  have localRun := replayLocal run (by decide +kernel)
  obtain ⟨out, schedule, projection, same⟩ := localRun.scheduled_owned env
    (fun e seen => entryOwned stack.space text privateStack e (eventsEq ▸ seen)) tick s rfl (fun _ _ => rfl)
  exact ⟨out, fun fpcr => eventsEq ▸ Schedule.ofLocal schedule (fun e seen => entryOwned stack.space text privateStack e (eventsEq ▸ seen)) fpcr, projection.symm, effect.2.2.2.1 ▸ same⟩

set_option maxRecDepth 10000 in
theorem entered_saved_slots {scope : BorrowScope} {s out : State}
    (stack : HashStack s.sp s.mem)
    (privateStack : ∀ p, (localFrame s.sp).Contains p → scope.exclusive p)
    (cells : SameCellsOn scope.protected (frameMem s 96#64) out.mem) (i : Fin 12) :
    out.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  let frame := Crypto.HMACSHA256.regionSlice (localFrame s.sp) 1696 96
  have frameEq : frame = ⟨s.sp - 96#64, 96⟩ := stackRegion_slice _ _ _ _ (by decide)
  have valid := stackRegion_valid s.sp 1792 stack.space
  have bytes : CellsOnRange out.mem (frameMem s 96#64)
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 := by
    intro j fits
    apply (cells _ (.inr (privateStack _ ?_))).symm
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply regionSlice_inside _ 1696 96 valid (by decide : 1696 + 96 ≤ 1792)
    have savedValid : frame.Valid := regionSlice_valid _ _ _ valid (by decide : 1696 + 96 ≤ 1792)
    have address := caller_region_contains_offset frame savedValid (8 * i.val + j) (by
      change 8 * i.val + j < 96
      have := i.isLt
      omega)
    rw [congrArg Region.base frameEq] at address
    exact address
  exact (readSized_cells_eq _ _ _ .X64 false bytes).trans
    (writeWords_word _ _ _ 12 i.val i.isLt (by decide))

#print axioms entry_effect
#print axioms entry_trace_pair
#print axioms entry_scheduled
#print axioms entered_saved_slots

end Crypto.Ed25519.Sign.ARM64
