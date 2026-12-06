import Proofs.Ed25519FePow.X86Loop
import Proofs.Ed25519PublicKey.X86PowerRoundPublicTrace

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)
open Crypto.X25519.Invert.X86_64 (shift_data test_data testLowBit skipZero)
open Crypto.Ed25519.PublicKey.X86_64
  (BoundPowerMultiply PowerFieldArgsView callerPowerMultiply_keeps fieldImages_checked fieldOperations field_replays
    observeScalarCode pointDecode powerBeforeLatch powerFieldArgs powerLatchCode powerLatch_observed powerLimbAddress
    powerLoadEvents powerLoad_observed powerMultiplyArgs powerMultiplyArguments powerMultiplyDisp powerMultiplyEntry
    powerMultiplySite powerMultiplyStart pushed_preserves
    powerMultiplyReady powerMultiplyResult powerProbeLoaded powerProbeLoad powerProbeLoad_effect powerProbeShifted
    powerProbeTest powerProbed powerRound powerSetupObserved powerShift powerSquared powerTailEvents scalarAccessTrace takesProduct)

theorem scalar_matched {base auth other s t code}
    (a : PowerAccess base auth s code) (b : PowerAccess base other t code)
    (same : observeScalarCode code s = observeScalarCode code t) :
    ∃ events, LinkedReplay base auth s events (run code s) ∧
      LinkedReplay base other t events (run code t) ∧ events.length = code.length :=
  ⟨_, .from_scalar (scalarAccessTrace a), same.symm ▸ .from_scalar (scalarAccessTrace b), (scalarAccessTrace a).event_count⟩

set_option maxRecDepth 8192 in
private theorem multiply_matched {product base auth other s t}
    (a : BoundPowerMultiply powerImage product base auth s) (b : BoundPowerMultiply powerImage product base other t)
    (alive : s.ms = none) (blive : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, LinkedReplay base auth s events (powerMultiplyResult product s) ∧
      LinkedReplay base other t events (powerMultiplyResult product t) ∧ events.length ≤ 4096 := by
  let ready := powerMultiplyReady product
  let called := powerMultiplyEntry product
  let disp := powerMultiplyDisp product
  have x := powerMultiplyArguments product s alive
  have y := powerMultiplyArguments product t blive
  have callPC : (ready s).rip = (ready t).rip := x.2.2.2.2.1.trans
    ((congrArg (fun v : Val => v + BitVec.ofNat 64 (powerMultiplySite product - powerMultiplyStart product)) pc).trans
      y.2.2.2.2.1.symm)
  have callStack := x.2.2.2.1.trans (sp.trans y.2.2.2.1.symm)
  have inputs (r : GPR) (neq : r ≠ .rsp) (same : (ready s).regs.get r = (ready t).regs.get r) :
      (called s).regs.get r = (called t).regs.get r :=
    (pushed_preserves _ disp a.call.live a.call.canonical r neq).trans
      (same.trans (pushed_preserves _ disp b.call.live b.call.canonical r neq).symm)
  have argEvents : observeScalarCode (powerMultiplyArgs product) s = observeScalarCode (powerMultiplyArgs product) t := by
    cases product
    · exact powerSetupObserved true alive blive pc
    · exact powerSetupObserved false alive blive pc
  obtain ⟨_, prepA, prepB, prepCount⟩ := scalar_matched a.args b.args argEvents
  have jumpA : LinkedReplay base auth (ready s) [((ready s).rip, seedCall disp, seedCallAccess (ready s))] (called s) :=
    .step .wrapper a.native.fetched (.direct disp a.native.live) a.native.grant (.nil _)
  have jumpB : LinkedReplay base other (ready t) [((ready t).rip, seedCall disp, seedCallAccess (ready t))] (called t) :=
    .step .wrapper b.native.fetched (.direct disp b.native.live) b.native.grant (.nil _)
  have callEvents : ([( (ready s).rip, seedCall disp, seedCallAccess (ready s))] : List Event) =
      [((ready t).rip, seedCall disp, seedCallAccess (ready t))] := by
    change [((ready s).rip, seedCall disp, [Crypto.ARM64.Imported.DataAccess.mk true ((ready s).regs.get .rsp - 8#64) 8])] =
      [((ready t).rip, seedCall disp, [Crypto.ARM64.Imported.DataAccess.mk true ((ready t).regs.get .rsp - 8#64) 8])]
    rw [callPC, callStack]
  obtain ⟨_, fieldA⟩ := field_replays .mul _ _ _ a.mul
  obtain ⟨_, fieldB⟩ := field_replays .mul _ _ _ b.mul
  have fa := fieldA
  have fb := fieldB
  rw [show Crypto.Ed25519.PublicKey.X86_64.fieldImage .mul = _ from fieldImages_checked.2.2.1] at fa fb
  have same := Crypto.X25519.Mul.X86_64.public_trace fa fb
    ⟨a.mul.entry.trans b.mul.entry.symm,
      a.native.stack.trans ((congrArg (· - 8#64) callStack).trans b.native.stack.symm),
      inputs .rsi (by decide) (x.2.1.trans ((congrArg (· + 32#64) sp).trans y.2.1.symm)),
      inputs .rdx (by decide) (x.2.2.1.trans ((congrArg (· + (if product then 0#64 else 32#64)) sp).trans y.2.2.1.symm)),
      inputs .rdi (by decide) (x.1.trans ((congrArg (· + 32#64) sp).trans y.1.symm))⟩
    a.mul.live b.mul.live (a.mul.mul rfl).left (a.mul.mul rfl).right (b.mul.mul rfl).left (b.mul.mul rfl).right
  refine ⟨_, (prepA.append jumpA).append (.from_multiplier fieldA),
    (prepB.append (callEvents.symm ▸ jumpB)).append (same.symm ▸ .from_multiplier fieldB), ?_⟩
  have argsBound : (powerMultiplyArgs product).length ≤ 15 := by cases product <;> decide +kernel
  have fieldBound : (fieldOperations .mul).length ≤ 4080 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, prepCount, fieldA.event_count]
  omega

set_option maxRecDepth 8192 in
private theorem probe_trace {base auth s e} (i : Fin 255) (r : ProbeRun base auth s i e) :
    LinkedReplay base auth (powerSquared s)
      (powerLoadEvents (powerSquared s).rip (powerLimbAddress (powerSquared s) i.val) ++
        powerTailEvents ((powerSquared s).rip + 15#64)) (powerProbed s) := by
  let start := powerSquared s
  let loaded := powerProbeLoaded s
  let shifted := powerProbeShifted s
  have loadEvents := powerLoad_observed start i r.square.result.live r.squareIndex
  have load : LinkedReplay base auth start (powerLoadEvents start.rip (powerLimbAddress start i.val)) loaded :=
    loadEvents ▸ LinkedReplay.from_scalar (scalarAccessTrace r.probe.load)
  have placement := r.probe.shift
  obtain ⟨_, fits, site, instr⟩ := placement.site
  have shift : LinkedReplay base auth loaded [(loaded.rip, powerShift, [])] shifted :=
    .step .wrapper (fetch_loaded placement.code site fits instr) (.control placement.live placement.form) placement.grant (.nil _)
  have stage := shift_data loaded placement.live
  have shiftedPC : shifted.rip = loaded.rip + 3#64 := stage.2.1
  have testPC : (step testLowBit shifted).rip = loaded.rip + 5#64 := by
    rw [(test_data shifted stage.2.2.1).2.1, shiftedPC, BitVec.add_assoc]
    rfl
  have trace : observeScalarCode powerProbeTest shifted =
      [(loaded.rip + 3#64, testLowBit, []), (loaded.rip + 5#64, skipZero, [])] := by
    change [(shifted.rip, testLowBit, _), ((step testLowBit shifted).rip, skipZero, _)] = _
    rw [shiftedPC, testPC]
    rfl
  have suffix : LinkedReplay base auth loaded (powerTailEvents loaded.rip) (powerProbed s) :=
    shift.append (trace ▸ LinkedReplay.from_scalar (scalarAccessTrace r.probe.test))
  have loadedPC : loaded.rip = start.rip + 15#64 := (powerProbeLoad_effect start i r.square.result.live r.squareIndex).1
  exact load.append (loadedPC ▸ suffix)

structure PublicLoopState (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  table : s.regs.get .r13 = t.regs.get .r13
  output : s.regs.get .rbx = t.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem round_matched {base auth other s t e} (i : Fin 255) (a : RoundRun base auth s i e) (b : RoundRun base other t i e)
    (alive : s.ms = none) (blive : t.ms = none) (same : PublicLoopState s t) :
    ∃ events, LinkedReplay base auth s events (powerRound base s) ∧ LinkedReplay base other t events (powerRound base t) ∧
      PublicLoopState (powerRound base s) (powerRound base t) ∧ events.length ≤ 8256 := by
  obtain ⟨_, squareA, squareB, squareCount⟩ := multiply_matched (product := false) (s := s) (t := t)
    a.probe.square b.probe.square alive blive same.pc same.stack
  have pcA : (powerSquared s).rip = base + 116#64 := multiply_return (product := false) (s := s) a.probe.square
  have pcB : (powerSquared t).rip = base + 116#64 := multiply_return (product := false) (s := t) b.probe.square
  have squareTable : (powerSquared s).regs.get .r13 = (powerSquared t).regs.get .r13 :=
    (callerPowerMultiply_keeps a.probe.square alive 3).trans
      (same.table.trans (callerPowerMultiply_keeps b.probe.square blive 3).symm)
  have probeEvents : powerLoadEvents (powerSquared s).rip (powerLimbAddress (powerSquared s) i.val) ++
      powerTailEvents ((powerSquared s).rip + 15#64) =
    powerLoadEvents (powerSquared t).rip (powerLimbAddress (powerSquared t) i.val) ++
      powerTailEvents ((powerSquared t).rip + 15#64) := by
    rw [pcA, pcB, powerLimbAddress, powerLimbAddress, squareTable]
  have probeA := probe_trace i a.probe
  have probeB := probeEvents.symm ▸ probe_trace i b.probe
  have probePC := a.probe.probe.pc.trans b.probe.probe.pc.symm
  have probeSP := a.probe.stack.trans (same.stack.trans b.probe.stack.symm)
  have selected : ∃ events, LinkedReplay base auth (powerProbed s) events (powerBeforeLatch base s) ∧
      LinkedReplay base other (powerProbed t) events (powerBeforeLatch base t) ∧ events.length ≤ 4096 := by
    by_cases bit : e.testBit i.val = true
    · have takeA : takesProduct base s := by simpa only [bit, if_true] using a.probe.probe.pc
      have takeB : takesProduct base t := by simpa only [bit, if_true] using b.probe.probe.pc
      unfold powerBeforeLatch
      rw [if_pos takeA, if_pos takeB]
      exact multiply_matched (product := true) (s := powerProbed s) (t := powerProbed t)
        (a.selected.product takeA) (b.selected.product takeB) a.probe.probe.live b.probe.probe.live probePC probeSP
    · have skipA : ¬takesProduct base s := by
        change (powerProbed s).rip ≠ base + 138#64
        rw [a.probe.probe.pc, if_neg bit]
        intro hyp
        have cancel := congrArg (fun pointer : Val => pointer - base) hyp
        change (base + 156#64) - base = (base + 138#64) - base at cancel
        rw [BitVec.add_comm base 156#64, BitVec.add_sub_cancel, BitVec.add_comm base 138#64, BitVec.add_sub_cancel] at cancel
        exact (show (156#64 : Val) ≠ 138#64 by decide) cancel
      have skipB : ¬takesProduct base t := by rw [takesProduct, ← probePC]; exact skipA
      unfold powerBeforeLatch
      rw [if_neg skipA, if_neg skipB]
      exact ⟨[], .nil _, .nil _, by decide⟩
  obtain ⟨_, chooseA, chooseB, selectCount⟩ := selected
  obtain ⟨_, lastA, lastB, lastCount⟩ := scalar_matched a.latch b.latch
    (powerLatch_observed (a.selected.pc.trans b.selected.pc.symm) a.selected.live b.selected.live)
  refine ⟨_, ((squareA.append probeA).append chooseA).append lastA,
    ((squareB.append probeB).append chooseB).append lastB,
    ⟨a.pc.trans b.pc.symm, a.stack.trans (same.stack.trans b.stack.symm),
      a.table.trans (same.table.trans b.table.symm), a.output.trans (same.output.trans b.output.symm)⟩, ?_⟩
  have latchBound : powerLatchCode.length ≤ 32 := by decide +kernel
  simp only [List.length_append, powerLoadEvents, powerTailEvents, List.length_cons, List.length_nil]
  omega

set_option maxRecDepth 8192 in
theorem loop_matched {base auth other s t e} (start : PublicLoopState s t) (n : Nat) (bound : n ≤ 255)
    (stepsA : ∀ j < 255, RoundRun base auth (powerLoop base s j) ⟨254 - j, by omega⟩ e)
    (stepsB : ∀ j < 255, RoundRun base other (powerLoop base t j) ⟨254 - j, by omega⟩ e)
    (liveA : ∀ j ≤ 255, (powerLoop base s j).ms = none)
    (liveB : ∀ j ≤ 255, (powerLoop base t j).ms = none) :
    ∃ events, LinkedReplay base auth s events (powerLoop base s n) ∧
      LinkedReplay base other t events (powerLoop base t n) ∧
      PublicLoopState (powerLoop base s n) (powerLoop base t n) ∧ events.length ≤ n * 8256 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, start, Nat.le_refl 0⟩
  | succ n ih =>
    have fit : n < 255 := by omega
    obtain ⟨_, preA, preB, same, before⟩ := ih (by omega) stepsA stepsB
    obtain ⟨_, stepA, stepB, now, after⟩ := round_matched ⟨254 - n, by omega⟩
      (stepsA n fit) (stepsB n fit) (liveA n (by omega)) (liveB n (by omega)) same
    exact ⟨_, preA.append stepA, preB.append stepB, now, by simp only [List.length_append]; omega⟩

end Crypto.Ed25519.FePow.X86_64
