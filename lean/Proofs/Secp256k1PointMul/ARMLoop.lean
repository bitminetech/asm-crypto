import Proofs.Secp256k1PointMul.ARMSelectRound

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

def counterPC (base : BitVec 64) (n : Nat) : BitVec 64 :=
  base + if n = 0 then 260#64 else 160#64

structure LoopState (base : BitVec 64) (s : State) (scalar : Nat) (point current : Point)
    (remaining : Nat) : Prop where
  work : Work base s
  scalarInput : WithScalar s
  scalarRead : scalarValue s = scalar
  pointRead : copiedBase s = residues point
  accumulatorRead : accumulator s = residues current
  index : s.readReg64 .x21 = BitVec.ofNat 64 remaining - 1#64
  pc : s.pc = counterPC base remaining

structure LoopFrame (s t : State) : Prop where
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  scalar : t.readReg64 .x20 = s.readReg64 .x20
  table : t.readReg64 .x28 = s.readReg64 .x28
  outside : ∀ p, ¬(traceWorkspace s).Contains p → t.mem.cells p = s.mem.cells p

def LoopFrame.refl (s : State) : LoopFrame s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem LoopFrame.trans {s t u : State} (a : LoopFrame s t) (b : LoopFrame t u) : LoopFrame s u := by
  have ws : traceWorkspace t = traceWorkspace s := by simp [traceWorkspace, a.stack]
  exact ⟨b.stack.trans a.stack, b.output.trans a.output, b.scalar.trans a.scalar, b.table.trans a.table,
    fun p h => (b.outside p (ws.symm ▸ h)).trans (a.outside p h)⟩

def Returned.frame {base : BitVec 64} {c : Child} {s t : State} (w : Work base s)
    (h : Returned c base s t) : LoopFrame s t :=
  ⟨h.registers.stack, h.registers.output, h.registers.scalar, h.registers.table, h.outside_work w⟩

theorem Selected.loopFrame {base : BitVec 64} {s t : State} {i : Fin 256} (w : Work base s)
    (h : Selected base s t i) : LoopFrame s t :=
  ⟨h.stack, h.output, h.scalar, h.table, fun p away => h.frame p
    (fun inside => away (regionSlice_inside _ _ _ w.readable.valid (by change 544 + 96 ≤ 832; decide) _ inside))⟩

theorem Selected.keeps_base {base : BitVec 64} {s t : State} {i : Fin 256} (w : Work base s)
    (h : Selected base s t i) : copiedBase t = copiedBase s := by
  have disjoint : (pointSlot s 0).Disjoint (pointSlot s 192) :=
    regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change 544 + 192 + 96 ≤ 832; decide)
  change PointAdd.ARM64.readPoint t (t.sp + 192#64) = PointAdd.ARM64.readPoint s (s.sp + 192#64)
  rw [h.stack]
  exact keep_point (read_slot w 736 96 (by decide)).valid
    (fun p inside => h.frame p (fun written => disjoint p ⟨written, inside⟩))

private theorem status_step (s : State) (i : Fin 256) (probe : Inspected s (examined s) i) :
    (selectRound s).readReg64 .x0 = s.readReg64 .x0 := by
  have prefixStatus (n : Nat) : (selectPrefix (masked s) n).readReg64 .x0 = (masked s).readReg64 .x0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have r := Crypto.AES128CTR.ARM64.decoded_register_frame (fun i => i == 0)
        selectCode (selectPrefix (masked s) n) (by decide +kernel)
      exact (r.regs 0 (by decide)).trans ih
  have b := Crypto.AES128CTR.ARM64.decoded_register_frame (fun i => i == 0)
    maskCode (examined s) (by decide +kernel)
  have c := Crypto.AES128CTR.ARM64.decoded_register_frame (fun i => i == 0)
    mulLatch (chosen s) (by decide +kernel)
  exact (c.regs 0 (by decide)).trans ((prefixStatus 12).trans ((b.regs 0 (by decide)).trans probe.zero))

structure CycleTranscript (base : BitVec 64) (s t : State)
    (events : List InstructionObservation) (n : Nat) : Prop where
  work : Work base s
  scalar : WithScalar s
  bound : n < 256
  pc : s.pc = base + 160#64
  index : s.readReg64 .x21 = BitVec.ofNat 64 n
  success : t.readReg64 .x0 = 0#64
  splitEvents : ∃ doubled added doubleEvents addEvents doubleBody addBody,
    LinkedExecution (imageAt base) s doubleEvents doubled ∧
    LinkedExecution (imageAt base) doubled addEvents added ∧
    Returned .double base s doubled ∧ Returned .add base doubled added ∧
    PointDouble.ARM64.Transcript (doubleBase base) (Child.double.entered s) doubleBody ∧
    PointAdd.ARM64.Transcript (addBase base) (Child.add.entered doubled) addBody ∧
    doubleEvents = Child.double.events s ++ doubleBody ∧ addEvents = Child.add.events doubled ++ addBody ∧
    t = selectRound added ∧ events = (doubleEvents ++ addEvents) ++ selectRoundEvents added

theorem LoopState.cycle {base : BitVec 64} {s : State} {scalar : Nat} {point acc : Point} {n : Nat}
    (ready : LoopState base s scalar point acc (n + 1)) (bound : n < 256) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧
      LoopState base t scalar point (round scalar point n acc) n ∧
      LoopFrame s t ∧ events.length ≤ 17423 ∧ CycleTranscript base s t events n := by
  let bit : Fin 256 := ⟨n, bound⟩
  have pc : s.pc = base + 160#64 := by simpa [counterPC] using ready.pc
  obtain ⟨d, doubleEvents, doublePath, dRet, doubleOut, dLen, doubleBody, doubleTrace, dEvents⟩ :=
    ready.work.run_double acc pc ready.accumulatorRead
  have dWork := dRet.kept_work ready.work doublePath
  have dFrame := dRet.frame ready.work
  obtain ⟨dScalar, dScalarRead⟩ := ready.scalarInput.kept doublePath dRet.registers dFrame.outside
  have dPC : d.pc = base + 172#64 := dRet.pc
  have dBase := (dRet.kept_base ready.work).trans ready.pointRead
  obtain ⟨a, addEvents, addPath, aRet, added, aLen, addBody, addTrace, aEvents⟩ :=
    dWork.run_add (double acc) point dPC doubleOut dBase
  have aWork := aRet.kept_work dWork addPath
  have aFrame := aRet.frame dWork
  obtain ⟨aScalar, aScalarRead⟩ := dScalar.kept addPath aRet.registers aFrame.outside
  have aPC : a.pc = base + 188#64 := aRet.pc
  have aIndex : a.readReg64 .x21 = BitVec.ofNat 64 bit.val :=
    aRet.registers.counter.trans (dRet.registers.counter.trans (by
      rw [ready.index, BitVec.ofNat_add]
      change BitVec.ofNat 64 n + 1#64 - 1#64 = BitVec.ofNat 64 n
      exact BitVec.add_sub_cancel _ _))
  obtain ⟨last, selected⟩ := select_round aWork aScalar bit aPC aIndex
  let t := selectRound a
  have tFrame := selected.loopFrame aWork
  have finalWork := aWork.kept last selected.stack selected.live
    (fun p atConst => tFrame.outside p (fun hit => aWork.apart p ⟨hit, atConst⟩))
  have ws : traceWorkspace t = traceWorkspace a := by simp [t, traceWorkspace, selected.stack]
  have sr : scalarRegion t = scalarRegion a := by simp [t, scalarRegion, selected.scalar]
  have scalarFit : WithScalar t := by
    refine ⟨?_, ?_⟩
    · rw [sr]
      exact ⟨aScalar.readable.valid, fun p hit =>
        Crypto.BlsFp2SignBit.ARM64.keeps_readable last p 1 (aScalar.readable.read p hit)⟩
    · rw [ws, sr]; exact aScalar.independent
  have selectedScalar : scalarValue t = scalarValue a := by
    unfold scalarValue
    rw [sr]
    have same := read_limbs_on aScalar.readable.valid (fun p hit =>
      tFrame.outside p (fun used => aScalar.independent p ⟨used, hit⟩)) 0 (by decide : 0 + 32 ≤ 32)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using congrArg
      Crypto.P256.ModAdd.Words.value same
  have out : accumulator t = residues (round scalar point n acc) := by
    rw [selected.out, aScalarRead, dScalarRead, ready.scalarRead, added, aRet.add_kept_alternate dWork, doubleOut]
    cases b : scalar.testBit n <;> simp [bit, round, b]
  have index : t.readReg64 .x21 = BitVec.ofNat 64 n - 1#64 := by
    rw [selected.counter, aIndex]
  refine ⟨t, _, (doublePath.append addPath).append last, ?_, (dFrame.trans aFrame).trans tFrame,
    ?_, ⟨ready.work, ready.scalarInput, bound, pc, ?_,
      (status_step a bit (inspect_effect a bit aIndex (aScalar.read_word bit))).trans aRet.success, d, a, doubleEvents, addEvents, doubleBody, addBody,
    doublePath, addPath, dRet, aRet, doubleTrace, addTrace, dEvents, aEvents, rfl, rfl⟩⟩
  · exact ⟨finalWork, scalarFit, selectedScalar.trans (aScalarRead.trans (dScalarRead.trans ready.scalarRead)),
      (selected.keeps_base aWork).trans ((aRet.kept_base dWork).trans dBase), out, index, by
        rw [selected.pc]
        by_cases z : n = 0 <;> simp [counterPC, bit, z, Nat.pos_iff_ne_zero]⟩
  · rw [List.length_append, List.length_append, selectRound_length]
    omega
  · exact dRet.registers.counter.symm.trans (aRet.registers.counter.symm.trans aIndex)

inductive LoopTranscript (base : BitVec 64) :
    Nat → State → State → List InstructionObservation → Prop where
  | done (s : State) : LoopTranscript base 0 s s []
  | step {n : Nat} {s middle t : State} {first rest : List InstructionObservation}
      (round : CycleTranscript base s middle first n) (tail : LoopTranscript base n middle t rest) :
      LoopTranscript base (n + 1) s t (first ++ rest)

theorem LoopState.execute {base : BitVec 64} {s : State} {scalar : Nat} {point current : Point} {n : Nat}
    (ready : LoopState base s scalar point current n) (bound : n ≤ 256) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧
      LoopState base t scalar point (run scalar point n current) 0 ∧
      LoopFrame s t ∧ events.length ≤ 17423 * n ∧ LoopTranscript base n s t events := by
  induction n generalizing s current with
  | zero => exact ⟨s, [], .nil s ready.work.active, ready, LoopFrame.refl s, by simp, .done s⟩
  | succ n ih =>
    obtain ⟨m, first, phase, middle, firstFrame, firstBound, firstTrace⟩ := ready.cycle (by omega)
    obtain ⟨t, rest, remainder, done, tailFrame, tailBound, tailTrace⟩ := ih middle (by omega)
    refine ⟨t, first ++ rest, phase.append remainder, done, firstFrame.trans tailFrame,
      ?_, .step firstTrace tailTrace⟩
    rw [List.length_append, Nat.mul_succ]
    omega

end Crypto.Secp256k1.PointMul.ARM64
