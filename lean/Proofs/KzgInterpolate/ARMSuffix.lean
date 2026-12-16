import Proofs.KzgInterpolate.ARMInverseRun
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.Kzg.Interpolate.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrFromU64.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


open Crypto.ARM64.Imported (observedAccessEvent caller_region_contains_offset addWithCarry64_add)
open Crypto.Baseline (CallAccess)
set_option maxHeartbeats 600000

def readyInvert (s : State) :=
  ((s.writeReg64 .x0 (s.readReg64 .x21)).writeReg64 .x1 (s.readReg64 .x20 + 2048#64)).setPC (s.pc + 8#64)

def readyShift (s : State) :=
  (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
    (inputAddress (s.pc - 100#64) arm64ReversalOrderDelta)).writeReg64
    .x2 (s.readReg64 .x20 + 2048#64)).setPC (s.pc + 12#64)

theorem prepare_invert_effect (s : State) : runDecoded prepareInvert s = readyInvert s := by
  simp (config := {decide := true}) [prepareInvert, readyInvert,runDecoded,mov,execInstWithSvc,
    execLogicalShift,evalLogical,shiftVal,shift64,execAddSubImm,evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

private theorem setup_scale (s : State) (d : Word) :
    runDecoded [mov .x0 .x19,.adr false .x1 d,.addSubImm .W64 .ADD .x2 .x20 2048 false] s =
      (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.pc + (4#64 + d))).writeReg64
        .x2 (s.readReg64 .x20 + 2048#64)).setPC (s.pc + 12#64) := by
  simp (config := {decide := true}) [runDecoded,mov,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,
    shift64,execAddSubImm,evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl

theorem prepare_shift_effect (s : State) : runDecoded prepareShift s = readyShift s := by
  have order : s.pc + (4#64 + BitVec.ofInt 64 (arm64ReversalOrderDelta - ((104 : Nat) : Int))) =
      inputAddress (s.pc - 100#64) arm64ReversalOrderDelta := by
    rw [inputAddress, BitVec.add_comm (BitVec.ofInt 64 arm64ReversalOrderDelta),
      BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  unfold prepareShift inputPointer
  rw [setup_scale,order]
  rfl

private theorem call_path {base : Word} {s : State} {site : Nat} {distance : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site) (fits : site < 2 ^ 64)
    (slot : decodeAt image site = some (.bl distance)) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl distance) s] (execute (.bl distance) s) := by
  have relative : (s.pc - base).toNat = site := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have address : (imageAt base Code.wrapper).fetch s.pc = some (.bl distance) :=
    Crypto.Kzg.FrPow.ARM64.declared_instruction arm64Instructions base s.pc site (.bl distance) relative slot
  exact .step (imageAt := imageAt base) (routine := Code.wrapper) (.call _) live address
    (loaded_fetch_of_fetch loaded address) (.nil _ live)

theorem invert_edge {base : Word} {s : State} (pc : s.pc = base + 96#64) :
    execute invertCall s = (s.writeReg64 .lr (base + 100#64)).setPC (invertBase base) := by
  rw [invertCall, call_state, pc, invertBase, inputAddress, BitVec.add_comm (BitVec.ofInt 64 arm64InvertDelta) base, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem wrapper_invert {base : Word} {s : State} (pc : s.pc = base + 88#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (readyInvert s) ∧
      events = decodedEvents prepareInvert s := by
  have ready : (runDecoded prepareInvert s).status = .Running := by
    rw [prepare_invert_effect]
    exact live
  obtain ⟨events, path⟩ := fragment_replay fragments.2.2.2.2.2.2.1 pc loaded ready
  have observations := path.decoded_events
  rw [prepare_invert_effect] at path
  exact ⟨events, path.event_count.trans rfl,
    replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted fragments.2.2.2.2.2.2.1), observations⟩

theorem invert_path {base : Word} {s : State} (pc : s.pc = base + 88#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 3 ∧
      LinkedExecution (imageAt base) s events
        (((readyInvert s).writeReg64 .lr (base + 100#64)).setPC (invertBase base)) ∧
      events = decodedEvents prepareInvert s ++ [instructionObservation invertCall (readyInvert s)] := by
  obtain ⟨events, count, first, observations⟩ := wrapper_invert pc loaded live
  have site : (readyInvert s).pc = base + BitVec.ofNat 64 arm64InvertCall := by
    change s.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ready : (readyInvert s).status = .Running := live
  have tail := call_path site (by decide) fragments.2.2.2.2.2.2.2.1 (first.keeps_code loaded) ready
  change LinkedExecution (imageAt base) (readyInvert s) [instructionObservation invertCall (readyInvert s)]
    (execute invertCall (readyInvert s)) at tail
  rw [invert_edge site] at tail
  exact ⟨_, by simp [count], first.append tail, congrArg (· ++ [_]) observations⟩

private theorem invert_args_trace (s : State) :
    decodedEvents prepareInvert s =
      [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp] := by
  change [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp] = _
  simp only [BitVec.add_assoc]
  all_goals rfl

def invertWrapperTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 88#64) sp, straightObs (base + 92#64) sp, ⟨base + 96#64, invertBase base, sp, sp, []⟩]

theorem invert_trace_exact {base : Word} {s : State} (pc : s.pc = base + 88#64) :
    decodedEvents prepareInvert s ++ [instructionObservation invertCall (readyInvert s)] =
      invertWrapperTrace base s.sp := by
  have site : (readyInvert s).pc = base + 96#64 := by
    change s.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have call : instructionObservation invertCall (readyInvert s) =
      ⟨base + 96#64,invertBase base,s.sp,s.sp,[]⟩ := by
    simp only [instructionObservation]
    change InstructionObservation.mk (readyInvert s).pc (execute invertCall (readyInvert s)).pc s.sp s.sp [] = _
    rw [invert_edge site,site]
    rfl
  rw [invert_args_trace,call,pc]
  simp [invertWrapperTrace, BitVec.add_assoc]

theorem invert_wrapper_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ invertWrapperTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 144) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 144; omega)
  simp only [invertWrapperTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨code 88 (by decide), by simp [observedAccessEvent,straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 92 (by decide), by simp [observedAccessEvent,straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 96 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

def invertEntry (base : Word) (s : State) := ((readyInvert s).writeReg64 .lr (base + 100#64)).setPC (invertBase base)

theorem shift_edge {base : Word} {s : State} (pc : s.pc = base + 112#64) :
    execute shiftCall s = (s.writeReg64 .lr (base + 116#64)).setPC (shiftBase base) := by
  rw [shiftCall, call_state, pc, shiftBase, inputAddress, BitVec.add_comm (BitVec.ofInt 64 arm64ShiftDelta) base, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem wrapper_shift {base : Word} {s : State} (pc : s.pc = base + 100#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 3 ∧ LinkedExecution (imageAt base) s events (readyShift s) ∧
      events = decodedEvents prepareShift s := by
  have ready : (runDecoded prepareShift s).status = .Running := by
    rw [prepare_shift_effect]
    exact live
  obtain ⟨events, path⟩ := fragment_replay fragments.2.2.2.2.2.2.2.2.1 pc loaded ready
  have observations := path.decoded_events
  rw [prepare_shift_effect] at path
  exact ⟨events, path.event_count.trans rfl,
    replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted fragments.2.2.2.2.2.2.2.2.1), observations⟩

theorem shift_path {base : Word} {s : State} (pc : s.pc = base + 100#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 4 ∧
      LinkedExecution (imageAt base) s events
        (((readyShift s).writeReg64 .lr (base + 116#64)).setPC (shiftBase base)) ∧
      events = decodedEvents prepareShift s ++ [instructionObservation shiftCall (readyShift s)] := by
  obtain ⟨events, count, first, observations⟩ := wrapper_shift pc loaded live
  have site : (readyShift s).pc = base + BitVec.ofNat 64 arm64ShiftCall := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have ready : (readyShift s).status = .Running := live
  have tail := call_path site (by decide) fragments.2.2.2.2.2.2.2.2.2.1 (first.keeps_code loaded) ready
  change LinkedExecution (imageAt base) (readyShift s) [instructionObservation shiftCall (readyShift s)]
    (execute shiftCall (readyShift s)) at tail
  rw [shift_edge site] at tail
  exact ⟨_, by simp [count], first.append tail, congrArg (· ++ [_]) observations⟩

private theorem shift_args_trace (s : State) :
    decodedEvents prepareShift s =
      [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 8#64) s.sp] := by
  change [straightObs (s.pc) s.sp, straightObs (s.pc + 4#64) s.sp, straightObs (s.pc + 4#64 + 4#64) s.sp] = _
  simp only [BitVec.add_assoc]
  all_goals rfl

def shiftWrapperTrace (base sp : Word) : List InstructionObservation :=
  [straightObs (base + 100#64) sp, straightObs (base + 104#64) sp, straightObs (base + 108#64) sp, ⟨base + 112#64, shiftBase base, sp, sp, []⟩]

theorem shift_trace_exact {base : Word} {s : State} (pc : s.pc = base + 100#64) :
    decodedEvents prepareShift s ++ [instructionObservation shiftCall (readyShift s)] =
      shiftWrapperTrace base s.sp := by
  have site : (readyShift s).pc = base + 112#64 := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have call : instructionObservation shiftCall (readyShift s) =
      ⟨base + 112#64,shiftBase base,s.sp,s.sp,[]⟩ := by
    simp only [instructionObservation]
    change InstructionObservation.mk (readyShift s).pc (execute shiftCall (readyShift s)).pc s.sp s.sp [] = _
    rw [shift_edge site,site]
    rfl
  rw [shift_args_trace,call,pc]
  simp [shiftWrapperTrace, BitVec.add_assoc]

theorem shift_wrapper_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ shiftWrapperTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 144) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 144; omega)
  simp only [shiftWrapperTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨code 100 (by decide), by simp [observedAccessEvent,straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 104 (by decide), by simp [observedAccessEvent,straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 108 (by decide), by simp [observedAccessEvent,straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 112 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

def shiftEntry (base : Word) (s : State) := ((readyShift s).writeReg64 .lr (base + 116#64)).setPC (shiftBase base)

end Crypto.Kzg.Interpolate.ARM64
