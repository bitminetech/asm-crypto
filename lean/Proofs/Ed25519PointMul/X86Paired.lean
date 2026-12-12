import Proofs.Ed25519PointMul.X86PairedRound
import Proofs.Ed25519PointMul.X86Scheduled

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointEncode.X86_64 (blockObservation_eq_scalar)
open Crypto.Ed25519.PublicKey.X86_64
  (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic snapshotWords_tracePublic)
open Crypto.Ed25519.PointDouble.X86_64 (pureEvents)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.X86_64 (Environment Event ReportedAccess savedReg)
open Crypto.Poly1305.X86_64 (callerStack)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem pointerEvents (s : Cpu) (live : s.ms = none) :
    blockObservation mulPointers s = pureEvents mulPointers s.rip := by
  simp (config := {decide := true}) [mulPointers, pureEvents, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]

private theorem entryPublic {base : Val} {c d : Call base} (same : SamePublic c d) :
    entryEvents c.cpu = entryEvents d.cpu := by
  have entryPC := c.entry.trans d.entry.symm
  have prologue : blockObservation mulSave c.cpu = blockObservation mulSave d.cpu := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 392#64 7 entryPC same.stack c.live d.live
  have a := mulSavedControl c.cpu c.live
  have b := mulSavedControl d.cpu d.live
  have afterSave := a.1.trans ((congrArg (· + 17#64) entryPC).trans b.1.symm)
  have sp : (mulSaved c.cpu).regs.get .rsp = (mulSaved d.cpu).regs.get .rsp := by
    rw [a.2.1, b.2.1]
    simp only [callerStack, same.stack]
  have pointers : blockObservation mulPointers (mulSaved c.cpu) = blockObservation mulPointers (mulSaved d.cpu) := by
    rw [pointerEvents _ a.2.2.2.2, pointerEvents _ b.2.2.2.2, afterSave]
  have p := mulPointersControl (mulSaved c.cpu) a.2.2.2.2
  have q := mulPointersControl (mulSaved d.cpu) b.2.2.2.2
  have rsi : (mulPointerReady c.cpu).regs.get .rsi = (mulPointerReady d.cpu).regs.get .rsi :=
    p.2.2.2.1.trans (a.2.2.1.trans (same.input.trans (b.2.2.1.symm.trans q.2.2.2.1.symm)))
  have copied := snapshotWords_tracePublic (s := mulPointerReady c.cpu) (t := mulPointerReady d.cpu)
    .rsi 256 (by decide) (p.1.trans ((congrArg (· + 6#64) afterSave).trans q.1.symm))
    (p.2.1.trans (sp.trans q.2.1.symm)) rsi p.2.2.2.2 q.2.2.2.2 16
  have snapshot : blockObservation mulBaseSnapshot (mulPointerReady c.cpu) =
      blockObservation mulBaseSnapshot (mulPointerReady d.cpu) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact copied.1
  obtain ⟨_, copyPC, copyS, copyT, _, _, _, _, liveS, liveT⟩ := copied
  have copyStack : (mulBaseSaved c.cpu).regs.get .rsp = (mulBaseSaved d.cpu).regs.get .rsp :=
    copyS.trans (p.2.1.trans (sp.trans (q.2.1.symm.trans copyT.symm)))
  have neutral := neutralPrefix_tracePublic (s := mulBaseSaved c.cpu) (t := mulBaseSaved d.cpu)
    copyPC copyStack liveS liveT 16
  have neutralEvents : blockObservation neutralCode (mulBaseSaved c.cpu) =
      blockObservation neutralCode (mulBaseSaved d.cpu) := neutral.1
  have index : blockObservation mulIndexCode (mulNeutral c.cpu) =
      blockObservation mulIndexCode (mulNeutral d.cpu) := by
    have pc : (mulNeutral c.cpu).rip = (mulNeutral d.cpu).rip := neutral.2.1
    change [( (mulNeutral c.cpu).rip, (⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩ : Instr), ([] : List Crypto.ARM64.Imported.DataAccess))] =
      [( (mulNeutral d.cpu).rip, (⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩ : Instr), ([] : List Crypto.ARM64.Imported.DataAccess))]
    rw [pc]
  unfold entryEvents
  rw [prologue, pointers, snapshot, neutralEvents, index]

private theorem roundReady {base : Val} {c : Call base} {s : Cpu} {n : Nat} (bound : n < 256)
    (cursor : LoopBoundary c s (n+1)) : RoundInputs c s ⟨n, bound⟩ :=
  ⟨by simpa using cursor.pc, cursor.sp, cursor.live, cursor.idx (by omega), cursor.scalar, cursor.dest⟩

private theorem roundFinish {base : Val} {c : Call base} {s t : Cpu} {n : Nat} (bound : n < 256)
    (step : RoundResult c s t ⟨n, bound⟩) : LoopBoundary c t n := by
  refine ⟨?_, step.sp, step.live, ?_, step.scalar, step.dest⟩
  · by_cases hz : n = 0
    · subst n; exact step.pc
    · have positive : 0 < n := by omega
      simpa [hz, positive] using step.pc
  · intro nonzero
    exact step.counter.trans (decrement ⟨n, bound⟩ nonzero)

private theorem pairedLoop {base : Val} {c d : Call base} (same : SamePublic c d)
    (remaining : Nat) (bound : remaining ≤ 256) {s t : Cpu} {past : List Event}
    (pathS : NativePath base c.borrowed c.cpu past s)
    (pathT : NativePath base d.borrowed d.cpu past t)
    (cursorS : LoopBoundary c s remaining) (cursorT : LoopBoundary d t remaining)
    (snapshotS : pointAt s (snapshot c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base)
    (snapshotT : pointAt t (snapshot d.cpu).base = pointAt d.cpu (inputRegion d.cpu).base)
    (refineS : Prefix (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt s (accumulatorRegion c.cpu).base) c.inputValid (256 - remaining))
    (refineT : Prefix (scalarAt d.cpu (scalarRegion d.cpu).base) (pointAt d.cpu (inputRegion d.cpu).base)
      (pointAt t (accumulatorRegion d.cpu).base) d.inputValid (256 - remaining)) :
    ∃ s' t' events, NativePath base c.borrowed s events s' ∧ NativePath base d.borrowed t events t' ∧
      events.length ≤ 3432 * remaining ∧ LoopBoundary c s' 0 ∧ LoopBoundary d t' 0 ∧
      (∀ p, ¬(roundScratch c.cpu).Contains p → s'.mem.read p = s.mem.read p) ∧
      (∀ p, ¬(roundScratch d.cpu).Contains p → t'.mem.read p = t.mem.read p) ∧
      Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
        (pointAt s' (accumulatorRegion c.cpu).base) c.inputValid ∧
      Result (scalarAt d.cpu (scalarRegion d.cpu).base) (pointAt d.cpu (inputRegion d.cpu).base)
        (pointAt t' (accumulatorRegion d.cpu).base) d.inputValid := by
  induction remaining generalizing s t past with
  | zero =>
    exact ⟨s, t, [], .nil _, .nil _, by simp, cursorS, cursorT, fun _ _ => rfl, fun _ _ => rfl,
      prefix_complete refineS, prefix_complete refineT⟩
  | succ n ih =>
    have fits : n < 256 := by omega
    obtain ⟨m, u, first, firstS, firstT, count, endS, endT, valueS, valueT⟩ := pairedRoundExact same
      pathS pathT ⟨n, fits⟩ (roundReady fits cursorS) (roundReady fits cursorT) refineS.1 refineT.1
      (snapshotS.symm ▸ c.inputValid) (snapshotT.symm ▸ d.inputValid)
    have nextValue {q : Call base} {before after : Cpu} (run : NativePath base q.borrowed q.cpu past before)
        (snap : pointAt before (snapshot q.cpu).base = pointAt q.cpu (inputRegion q.cpu).base)
        (previous : Prefix (scalarAt q.cpu (scalarRegion q.cpu).base) (pointAt q.cpu (inputRegion q.cpu).base)
          (pointAt before (accumulatorRegion q.cpu).base) q.inputValid (256 - (n+1)))
        (value : RoundValue q before after ⟨n, fits⟩) :
        Prefix (scalarAt q.cpu (scalarRegion q.cpu).base) (pointAt q.cpu (inputRegion q.cpu).base)
          (pointAt after (accumulatorRegion q.cpu).base) q.inputValid (256 - n) := by
      obtain ⟨doubled, added, mathD, mathA, picked⟩ := value.exactValue
      rw [snap] at mathA
      rw [scalarPreserved q run] at picked
      have next := prefix_next (show 256 - (n+1) < 256 by omega) previous mathD mathA
      have indexShape : 255 - (256 - (n+1)) = n := by omega
      have processed : 256 - (n+1) + 1 = 256 - n := by omega
      rwa [indexShape, processed, ← picked] at next
    obtain ⟨s', t', later, restS, restT, laterCount, lastS, lastT, frameS, frameT, formS, formT⟩ := ih (by omega)
      (pathS.append firstS) (pathT.append firstT) (roundFinish fits endS) (roundFinish fits endT)
      ((roundKeepsSnapshot c endS.frame).trans snapshotS) ((roundKeepsSnapshot d endT.frame).trans snapshotT)
      (nextValue pathS snapshotS refineS valueS) (nextValue pathT snapshotT refineT valueT)
    refine ⟨s', t', first ++ later, firstS.append restS, firstT.append restT, ?_, lastS, lastT,
      fun p h => (frameS p h).trans (endS.frame p h), fun p h => (frameT p h).trans (endT.frame p h), formS, formT⟩
    rw [List.length_append, Nat.mul_succ]
    omega

structure PairedBoundary {base : Val} (c : Call base) (out : Cpu) : Prop where
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  point : WellFormed (pointAt out (outputRegion c.cpu).base)

private theorem serialResult_ofBoundary {base : Val} {c : Call base} {s t : Cpu} {events : List Event}
    (path : NativePath base c.borrowed c.cpu events t) (abi : ReturnBoundary c.cpu s t)
    (result : Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt t (outputRegion c.cpu).base) c.inputValid) : SerialResult c t :=
  ⟨result, abi.pc, abi.live, abi.stack, abi.status, abi.saved, path.platform,
    fun p _ stable => path.keepsNonWritable p (fun h => stable h.2)⟩

set_option maxHeartbeats 4000000 in
theorem serialPairedResult {base : Val} {c d : Call base} (same : SamePublic c d) :
    ∃ s t events, NativePath base c.borrowed c.cpu events s ∧ NativePath base d.borrowed d.cpu events t ∧
      events.length ≤ 878691 ∧ SerialResult c s ∧ SerialResult d t := by
  have a := startReplay c
  have b := startReplay d
  have enterEq := entryPublic same
  have pathB := b.path
  rw [← enterEq] at pathB
  have cursorA : LoopBoundary c (mulEntered c.cpu) 256 :=
    ⟨a.inputs.pc, a.inputs.sp, a.inputs.live, fun _ => a.inputs.idx, a.inputs.scalar, a.inputs.dest⟩
  have cursorB : LoopBoundary d (mulEntered d.cpu) 256 :=
    ⟨b.inputs.pc, b.inputs.sp, b.inputs.live, fun _ => b.inputs.idx, b.inputs.scalar, b.inputs.dest⟩
  have firstC : Prefix (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt (mulEntered c.cpu) (accumulatorRegion c.cpu).base) c.inputValid 0 := by
    rw [a.zero]
    exact prefix_initial c.inputValid neutralValid neutralAffine
  have firstD : Prefix (scalarAt d.cpu (scalarRegion d.cpu).base) (pointAt d.cpu (inputRegion d.cpu).base)
      (pointAt (mulEntered d.cpu) (accumulatorRegion d.cpu).base) d.inputValid 0 := by
    rw [b.zero]
    exact prefix_initial d.inputValid neutralValid neutralAffine
  obtain ⟨s, t, rounds, loopA, loopB, roundsCount, endA, endB, frameA, frameB, formA, formB⟩ :=
    pairedLoop same 256 (by decide) a.path pathB cursorA cursorB a.snapshot b.snapshot firstC firstD
  let pathA := a.path.append loopA
  let pathB := pathB.append loopB
  obtain ⟨u, outputA⟩ := outputReplay c pathA endA
  obtain ⟨v, outputB⟩ := outputReplay d pathB endB
  have tailA := returnTail c pathA frameA outputA
  have tailB := returnTail d pathB frameB outputB
  obtain ⟨retA, backA, retCount, traceA⟩ := returnTrace tailA
  obtain ⟨retB, backB, _, traceB⟩ := returnTrace tailB
  have link := tailA.pc.trans tailB.pc.symm
  have stack := tailA.stack.trans ((congrArg (· - 440#64) same.stack).trans tailB.stack.symm)
  have back : retA = retB := traceA.trans ((callerReturn_tracePublic 392#64 7 link stack tailA.live tailB.live).trans traceB.symm)
  have copy : outputEvents base (s.regs.get .rsp) (s.regs.get .rbx) =
      outputEvents base (t.regs.get .rsp) (t.regs.get .rbx) := by
    rw [endA.sp, endB.sp, endA.dest, endB.dest, same.stack, same.output]
  have allB := pathB.append (outputB.path.append backB)
  rw [← copy, ← back] at allB
  have abiA := tailA.effect
  have abiB := tailB.effect
  have outputEqA : pointAt (returned u) (outputRegion c.cpu).base = pointAt s (accumulatorRegion c.cpu).base := by
    have retained : pointAt (returned u) (outputRegion c.cpu).base = pointAt u (outputRegion c.cpu).base := by
      unfold pointAt
      rw [abiA.memory]
    exact retained.trans outputA.bytes
  have outputEqB : pointAt (returned v) (outputRegion d.cpu).base = pointAt t (accumulatorRegion d.cpu).base := by
    have retained : pointAt (returned v) (outputRegion d.cpu).base = pointAt v (outputRegion d.cpu).base := by
      unfold pointAt
      rw [abiB.memory]
    exact retained.trans outputB.bytes
  have exactA : Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt (returned u) (outputRegion c.cpu).base) c.inputValid := by
    rw [outputEqA]
    exact formA
  have exactB : Result (scalarAt d.cpu (scalarRegion d.cpu).base) (pointAt d.cpu (inputRegion d.cpu).base)
      (pointAt (returned v) (outputRegion d.cpu).base) d.inputValid := by
    rw [outputEqB]
    exact formB
  let events := (entryEvents c.cpu ++ rounds) ++
    (outputEvents base (s.regs.get .rsp) (s.regs.get .rbx) ++ retA)
  have allA : NativePath base c.borrowed c.cpu events (returned u) :=
    pathA.append (outputA.path.append backA)
  have allB' : NativePath base d.borrowed d.cpu events (returned v) := allB
  have outCount : (outputEvents base (s.regs.get .rsp) (s.regs.get .rbx)).length = 33 := by
    rw [outputEvents, List.length_append, copyEvents_count]
    rfl
  have count : events.length ≤ 878691 := by
    have startCount : (entryEvents c.cpu).length = 58 := a.count
    dsimp only [events]
    rw [List.length_append, List.length_append, List.length_append, startCount, outCount, retCount]
    omega
  exact ⟨returned u, returned v, events, allA, allB', count,
    serialResult_ofBoundary allA abiA exactA, serialResult_ofBoundary allB' abiB exactB⟩

theorem serialPairedBoundary {base : Val} {c d : Call base} (same : SamePublic c d) :
    ∃ s t events, NativePath base c.borrowed c.cpu events s ∧ NativePath base d.borrowed d.cpu events t ∧
      PairedBoundary c s ∧ PairedBoundary d t := by
  obtain ⟨s, t, events, left, right, _, resultS, resultT⟩ := serialPairedResult same
  exact ⟨s, t, events, left, right,
    ⟨resultS.pc, resultS.live, resultS.stack, resultS.saved, (by obtain ⟨good, _⟩ := resultS.result; exact good)⟩,
    ⟨resultT.pc, resultT.live, resultT.stack, resultT.saved, (by obtain ⟨good, _⟩ := resultT.result; exact good)⟩⟩

#print axioms serialPairedResult

theorem serialPaired {base : Val} {c d : Call base} (same : SamePublic c d) :
    ∃ s t events, NativePath base c.borrowed c.cpu events s ∧ NativePath base d.borrowed d.cpu events t := by
  obtain ⟨s, t, events, left, right, _, _⟩ := serialPairedBoundary same
  exact ⟨s, t, events, left, right⟩

theorem scheduleBoundary {base : Val} (c : Call base) (env : Environment (borrow base c.cpu))
    {serial : Cpu} {events : List Event} (path : NativePath base c.borrowed c.cpu events serial)
    (boundary : PairedBoundary c serial) :
    ∃ out, ScheduledPath base c.auth env 0 c.cpu events out ∧ PairedBoundary c out ∧
      ∀ e ∈ events, CallAccess (borrow base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨memory, run, kept⟩ := schedule c env path
  have bytes : pointAt {serial with mem := memory} (outputRegion c.cpu).base =
      pointAt serial (outputRegion c.cpu).base := by
    apply pointAt_congr c.outputFits rfl
    intro p here
    exact kept p (.inr (.inr here))
  exact ⟨_, run, ⟨boundary.pc, boundary.live, boundary.stack, boundary.saved, bytes.symm ▸ boundary.point⟩,
    path.accesses c.scoped⟩

theorem actualPaired {base : Val} {c d : Call base} (same : SamePublic c d)
    (envC : Environment (borrow base c.cpu)) (envD : Environment (borrow base d.cpu)) :
    ∃ s t events, ScheduledPath base c.auth envC 0 c.cpu events s ∧ ScheduledPath base d.auth envD 0 d.cpu events t := by
  obtain ⟨_, _, events, a, b⟩ := serialPaired same
  obtain ⟨_, a, _⟩ := schedule c envC a
  obtain ⟨_, b, _⟩ := schedule d envD b
  exact ⟨_, _, events, a, b⟩

#print axioms actualPaired

end Crypto.Ed25519.PointMul.X86_64
