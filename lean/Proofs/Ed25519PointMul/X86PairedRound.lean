import Proofs.Ed25519PointMul.X86Round
import Proofs.Ed25519PointMul.X86PairedChildren

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.X86_64 (Event savedReg)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PointDouble.X86_64 (pureEvents)

private theorem dispatchArgsPublic (ch : Child) (s : Cpu) (live : s.ms = none) :
    blockObservation ch.args s = pureEvents ch.args s.rip := by
  cases ch <;> simp (config := {decide := true}) [Child.args, mulDoubleArgs, mulAddArgs,
    Crypto.Poly1305.X86_64.move, pureEvents, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]

structure SamePublic {base : Val} (c d : Call base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  scalar : (scalarRegion c.cpu).base = (scalarRegion d.cpu).base
  input : (inputRegion c.cpu).base = (inputRegion d.cpu).base
  output : (outputRegion c.cpu).base = (outputRegion d.cpu).base
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

private theorem dispatchPublic {base : Val} {c d : Call base} {s t u v : Cpu} {ch : Child}
    {evA evB : List Event}
    (a : Dispatch base ch c.borrowed s u evA) (b : Dispatch base ch d.borrowed t v evB)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveA : s.ms = none) (liveB : t.ms = none) :
    evA = evB := by
  rw [a.observed, b.observed, dispatchArgsPublic _ _ liveA, dispatchArgsPublic _ _ liveB, pc, stack]

private theorem roundRight {base : Val} {c : Call base} {s u d v : Cpu} {ed ea : List Event}
    (idx : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64)
    (setupD : Dispatch base .double c.borrowed s u ed) (resultD : ChildResult c .double u d)
    (setupA : Dispatch base .add c.borrowed d v ea) :
    pointAt v (snapshot c.cpu).base = pointAt s (snapshot c.cpu).base := by
  apply roundKeepsSnapshot c
  intro p outside
  have link := roundOutside c (off := 712) (bytes := 8) (by decide) (by decide) p outside
  have scratch := roundOutside c (off := 192) (bytes := 520) (by decide) (by decide) p outside
  have output := roundOutside c (off := 848) (bytes := 128) (by decide) (by decide) p outside
  exact (setupA.keeps resultD.stack p link).trans ((resultD.frame p scratch output).trans (setupD.keeps idx p link))

structure RoundValue {base : Val} (c : Call base) (s t : Cpu) (i : Fin 256) : Prop where
  valid : WellFormed (pointAt t (accumulatorRegion c.cpu).base)
  exactValue : ∃ doubled added,
    (Crypto.Ed25519.PointEncode.fields doubled).point =
      Crypto.Ed25519.PublicKey.double (Crypto.Ed25519.PointEncode.fields
        (pointAt s (accumulatorRegion c.cpu).base)).point ∧
    (Crypto.Ed25519.PointEncode.fields added).point =
      Crypto.Ed25519.PublicKey.add (Crypto.Ed25519.PointEncode.fields doubled).point
        (Crypto.Ed25519.PointEncode.fields (pointAt s (snapshot c.cpu).base)).point ∧
    pointAt t (accumulatorRegion c.cpu).base =
      if ScalarBit (scalarAt s (scalarRegion c.cpu).base) i.val then added else doubled

private theorem finishPairedRound {base : Val} {c : Call base} {s u d v a : Cpu}
    {dispatchD dispatchA evA past : List Event} (i : Fin 256) (input : RoundInputs c s i)
    (setupD : Dispatch base .double c.borrowed s u dispatchD)
    (resultD : ChildResult c .double u d) (setupA : Dispatch base .add c.borrowed d v dispatchA)
    (resultA : ChildResult c .add v a)
    (prefixA : NativePath base c.borrowed c.cpu past v)
    (retA : NativePath base c.borrowed v evA a) :
    ∃ t, NativePath base c.borrowed a (suffixEvents base (scalarAddress a) (a.regs.get .rsp)) t ∧
      RoundResult c s t i ∧ RoundValue c s t i := by
  have saved (j : Fin 6) : a.regs.get (savedReg j) = s.regs.get (savedReg j) :=
    (resultA.saved j).trans ((setupA.saved j).trans ((resultD.saved j).trans (setupD.saved j)))
  have aScalar : a.regs.get .rbp = (scalarRegion c.cpu).base := (saved ⟨1, by decide⟩).trans input.scalar
  have aIndex : a.regs.get .r12 = BitVec.ofNat 64 i.val := (saved ⟨2, by decide⟩).trans input.idx
  have aDest : a.regs.get .rbx = (outputRegion c.cpu).base := (saved ⟨0, by decide⟩).trans input.dest
  have aFrame (p : Val) (outside : ¬(roundScratch c.cpu).Contains p) : a.mem.read p = s.mem.read p := by
    have link := roundOutside c (off := 712) (bytes := 8) (by decide) (by decide) p outside
    have ds := roundOutside c (off := 192) (bytes := 520) (by decide) (by decide) p outside
    have dr := roundOutside c (off := 848) (bytes := 128) (by decide) (by decide) p outside
    have ass := roundOutside c (off := 0) (bytes := 712) (by decide) (by decide) p outside
    have ar := roundOutside c (off := 720) (bytes := 128) (by decide) (by decide) p outside
    exact (resultA.frame p ass ar).trans ((setupA.keeps resultD.stack p link).trans
      ((resultD.frame p ds dr).trans (setupD.keeps input.sp p link)))
  have scalarBytes : scalarAt a (scalarRegion c.cpu).base = scalarAt s (scalarRegion c.cpu).base := by
    apply scalarAt_congr c.scalarFits rfl
    intro p hp
    exact aFrame p (fun h => c.stackShared p
      (slice_inside c.stackValid (by change 976 ≤ 1160; decide) (by decide) p h)
        (.inr (.inr (.inr (.inl hp)))))
  have keptDouble : pointAt a (doubledRegion c.cpu).base = pointAt d (doubledRegion c.cpu).base := by
    apply pointAt_congr (doubledValid c) rfl
    intro p hp
    have outside {off bytes : Nat} (fit : off+bytes ≤ 1160) (positive : 0 < bytes) (away : off+bytes ≤ 848) :
        ¬(slice (stackRegion c.cpu) off bytes).Contains p := fun h =>
      c.sliceApart fit (by decide) positive (by decide) (.inl away) p ⟨h, hp⟩
    exact (resultA.frame p (outside (by decide) (by decide) (by decide))
      (outside (by decide) (by decide) (by decide))).trans
      (setupA.keeps resultD.stack p (outside (by decide) (by decide) (by decide)))
  obtain ⟨t, suffix, step⟩ := suffixReplay c a i (c.keepsText (prefixA.append retA) c.text)
    resultA.pc resultA.live resultA.stack aScalar aIndex
  have final : RoundResult c s t i :=
    ⟨step.pc, step.stack, step.live, step.counter, step.scalar.trans aScalar, step.destination.trans aDest,
      fun p hp => (step.frame p (roundOutside c (off := 720) (bytes := 128) (by decide) (by decide) p hp)).trans (aFrame p hp)⟩

  refine ⟨t, suffix, final, ⟨?_, ?_⟩⟩
  · rw [step.acc]
    split
    · exact resultA.valid
    · rw [keptDouble]
      exact resultD.valid
  · have uIn : pointAt u (accumulatorRegion c.cpu).base = pointAt s (accumulatorRegion c.cpu).base := by
      apply pointAt_congr (accumulatorValid c) rfl
      intro p hp
      exact setupD.keeps input.sp p (fun hit =>
        c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
    have vIn : pointAt v (doubledRegion c.cpu).base = pointAt d (doubledRegion c.cpu).base := by
      apply pointAt_congr (doubledValid c) rfl
      intro p hp
      exact setupA.keeps resultD.stack p (fun hit =>
        c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
    refine ⟨pointAt d (doubledRegion c.cpu).base, pointAt a (accumulatorRegion c.cpu).base, ?_, ?_, ?_⟩
    · rw [← uIn]
      exact resultD.coordinates
    · rw [← vIn, ← roundRight input.sp setupD resultD setupA]
      exact resultA.coordinates
    · rw [step.acc, scalarSelected_eq a i aIndex, aScalar, scalarBytes, keptDouble]

theorem pairedRoundExact {base : Val} {c e : Call base} (same : SamePublic c e)
    {s t : Cpu} {past : List Event}
    (prefixS : NativePath base c.borrowed c.cpu past s)
    (prefixT : NativePath base e.borrowed e.cpu past t) (i : Fin 256)
    (inputS : RoundInputs c s i) (inputT : RoundInputs e t i)
    (validS : WellFormed (pointAt s (accumulatorRegion c.cpu).base))
    (validT : WellFormed (pointAt t (accumulatorRegion e.cpu).base))
    (rightS : WellFormed (pointAt s (snapshot c.cpu).base))
    (rightT : WellFormed (pointAt t (snapshot e.cpu).base)) :
    ∃ s' t' events, NativePath base c.borrowed s events s' ∧ NativePath base e.borrowed t events t' ∧
      events.length ≤ 3432 ∧ RoundResult c s s' i ∧ RoundResult e t t' i ∧
      RoundValue c s s' i ∧ RoundValue e t t' i := by
  obtain ⟨uS, setupEventsS, setupDS⟩ :=
    dispatch c .double s (c.keepsText prefixS c.text) inputS.pc inputS.live inputS.sp
  let pathDS := prefixS.append setupDS.path
  let layoutDS := setupDS.layout inputS.sp
  have validDS : WellFormed (pointAt uS (Child.input .double c.cpu).base) := by
    have sameInput : pointAt uS (accumulatorRegion c.cpu).base = pointAt s (accumulatorRegion c.cpu).base := by
      apply pointAt_congr (accumulatorValid c) rfl
      intro p hp
      exact setupDS.keeps inputS.sp p (fun hit =>
        c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
    exact sameInput.symm ▸ validS
  let callDS := doubleCall c setupDS pathDS layoutDS validDS
  obtain ⟨uT, setupEventsT, setupDT⟩ :=
    dispatch e .double t (e.keepsText prefixT e.text) inputT.pc inputT.live inputT.sp
  let pathDT := prefixT.append setupDT.path
  let layoutDT := setupDT.layout inputT.sp
  have validDT : WellFormed (pointAt uT (Child.input .double e.cpu).base) := by
    have sameInput : pointAt uT (accumulatorRegion e.cpu).base = pointAt t (accumulatorRegion e.cpu).base := by
      apply pointAt_congr (accumulatorValid e) rfl
      intro p hp
      exact setupDT.keeps inputT.sp p (fun hit =>
        e.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
    exact sameInput.symm ▸ validT
  let callDT := doubleCall e setupDT pathDT layoutDT validDT

  have stackS : s.regs.get .rsp = t.regs.get .rsp := inputS.sp.trans ((congrArg (· - 440#64) same.stack).trans inputT.sp.symm)
  have startEvents := dispatchPublic setupDS setupDT (inputS.pc.trans inputT.pc.symm) stackS inputS.live inputT.live
  have publicD : PointDouble.X86_64.SamePublic callDS.toInvocation callDT.toInvocation := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change uS.regs.get .rsp = uT.regs.get .rsp
      rw [layoutDS.sp, layoutDT.sp, returnSlot, returnSlot, slice, slice, stackRegion, stackRegion, same.stack]
    · change (PointDouble.X86_64.inputRegion uS).base = (PointDouble.X86_64.inputRegion uT).base
      rw [layoutDS.doubleIn, layoutDT.doubleIn]
      simp [Child.input, slice, stackRegion, same.stack]
    · change (PointDouble.X86_64.outputRegion uS).base = (PointDouble.X86_64.outputRegion uT).base
      rw [layoutDS.doubleOut, layoutDT.doubleOut]
      simp [Child.output, slice, stackRegion, same.stack]
    · exact setupDS.returnWord.trans setupDT.returnWord.symm
  obtain ⟨dS, dT, evD, childDS, childDT, countD, rawDS, rawDT⟩ :=
    PointDouble.X86_64.pairedResult publicD callDS.scoped callDT.scoped
  have ⟨retDS, resultDS⟩ := transportDouble c setupDS pathDS layoutDS validDS childDS rawDS
  let ranDS := pathDS.append retDS
  obtain ⟨vS, addEventsS, setupAS⟩ := dispatch c .add dS
    (c.keepsText ranDS c.text) resultDS.pc resultDS.live resultDS.stack
  let pathAS := ranDS.append setupAS.path
  let layoutAS := setupAS.layout resultDS.stack
  have validAS : WellFormed (pointAt vS (Child.input .add c.cpu).base) := by
    have sameInput : pointAt vS (doubledRegion c.cpu).base = pointAt dS (doubledRegion c.cpu).base := by
      apply pointAt_congr (doubledValid c) rfl
      intro p hp
      exact setupAS.keeps resultDS.stack p (fun hit =>
        c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
    exact sameInput.symm ▸ resultDS.valid
  have rightAS : WellFormed (pointAt vS (snapshot c.cpu).base) :=
    (roundRight inputS.sp setupDS resultDS setupAS).symm ▸ rightS
  let callAS := addCall c setupAS pathAS layoutAS validAS rightAS
  have ⟨retDT, resultDT⟩ := transportDouble e setupDT pathDT layoutDT validDT childDT rawDT
  let ranDT := pathDT.append retDT
  obtain ⟨vT, addEventsT, setupAT⟩ := dispatch e .add dT
    (e.keepsText ranDT e.text) resultDT.pc resultDT.live resultDT.stack
  let pathAT := ranDT.append setupAT.path
  let layoutAT := setupAT.layout resultDT.stack
  have validAT : WellFormed (pointAt vT (Child.input .add e.cpu).base) := by
    have sameInput : pointAt vT (doubledRegion e.cpu).base = pointAt dT (doubledRegion e.cpu).base := by
      apply pointAt_congr (doubledValid e) rfl
      intro p hp
      exact setupAT.keeps resultDT.stack p (fun hit =>
        e.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
    exact sameInput.symm ▸ resultDT.valid
  have rightAT : WellFormed (pointAt vT (snapshot e.cpu).base) :=
    (roundRight inputT.sp setupDT resultDT setupAT).symm ▸ rightT
  let callAT := addCall e setupAT pathAT layoutAT validAT rightAT

  have stackD : dS.regs.get .rsp = dT.regs.get .rsp :=
    resultDS.stack.trans ((congrArg (· - 440#64) same.stack).trans resultDT.stack.symm)
  have nextEvents := dispatchPublic setupAS setupAT (resultDS.pc.trans resultDT.pc.symm) stackD resultDS.live resultDT.live
  have publicA : PointAdd.X86_64.SamePublic callAS.toInvocation callAT.toInvocation := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change vS.regs.get .rsp = vT.regs.get .rsp
      rw [layoutAS.sp, layoutAT.sp, returnSlot, returnSlot, slice, slice, stackRegion, stackRegion, same.stack]
    · change (PointAdd.X86_64.inputRegion vS).base = (PointAdd.X86_64.inputRegion vT).base
      rw [layoutAS.addIn, layoutAT.addIn]
      simp [Child.input, slice, stackRegion, same.stack]
    · change (PointAdd.X86_64.rightRegion vS).base = (PointAdd.X86_64.rightRegion vT).base
      rw [layoutAS.addRight, layoutAT.addRight]
      simp [snapshot, slice, stackRegion, same.stack]
    · change (PointAdd.X86_64.outputRegion vS).base = (PointAdd.X86_64.outputRegion vT).base
      rw [layoutAS.addOut, layoutAT.addOut]
      simp [Child.output, slice, stackRegion, same.stack]
    · exact setupAS.returnWord.trans setupAT.returnWord.symm
  obtain ⟨aS, aT, evA, childAS, childAT, countA, rawAS, rawAT⟩ :=
    PointAdd.X86_64.pairedResult publicA callAS.scoped callAT.scoped
  have ⟨retAS, resultAS⟩ := transportAdd c setupAS pathAS layoutAS validAS rightAS childAS rawAS
  have ⟨retAT, resultAT⟩ := transportAdd e setupAT pathAT layoutAT validAT rightAT childAT rawAT
  obtain ⟨s', fs, rs, vs⟩ := finishPairedRound i inputS setupDS resultDS setupAS resultAS pathAS retAS
  obtain ⟨t', ft, rt, vt⟩ := finishPairedRound i inputT setupDT resultDT setupAT resultAT pathAT retAT
  have savedS (j : Fin 6) := (resultAS.saved j).trans ((setupAS.saved j).trans ((resultDS.saved j).trans (setupDS.saved j)))
  have savedT (j : Fin 6) := (resultAT.saved j).trans ((setupAT.saved j).trans ((resultDT.saved j).trans (setupDT.saved j)))
  have sp := resultAS.stack.trans ((congrArg (· - 440#64) same.stack).trans resultAT.stack.symm)
  have scalar : aS.regs.get .rbp = aT.regs.get .rbp := (savedS ⟨1, by decide⟩).trans (inputS.scalar.trans (same.scalar.trans (inputT.scalar.symm.trans (savedT ⟨1, by decide⟩).symm)))
  have idx : aS.regs.get .r12 = aT.regs.get .r12 := (savedS ⟨2, by decide⟩).trans (inputS.idx.trans (inputT.idx.symm.trans (savedT ⟨2, by decide⟩).symm))
  have address : scalarAddress aS = scalarAddress aT := by unfold scalarAddress; rw [scalar, idx]
  have back : suffixEvents base (scalarAddress aS) (aS.regs.get .rsp) =
      suffixEvents base (scalarAddress aT) (aT.regs.get .rsp) := by rw [address, sp]
  have path := setupDT.path.append (retDT.append (setupAT.path.append (retAT.append ft)))
  rw [← startEvents, ← nextEvents, ← back] at path
  refine ⟨s', t', _, setupDS.path.append (retDS.append (setupAS.path.append (retAS.append fs))),
    path, ?_, rs, rt, vs, vt⟩
  simp only [List.length_append, setupDS.count, setupAS.count, suffixEvents_count]
  change 2 + 1 + (evD.length + (3 + 1 + (evA.length + 155))) ≤ 3432
  omega

theorem pairedRound {base : Val} {c e : Call base} (same : SamePublic c e)
    {s t : Cpu} {past : List Event}
    (prefixS : NativePath base c.borrowed c.cpu past s)
    (prefixT : NativePath base e.borrowed e.cpu past t) (i : Fin 256)
    (inputS : RoundInputs c s i) (inputT : RoundInputs e t i)
    (validS : WellFormed (pointAt s (accumulatorRegion c.cpu).base))
    (validT : WellFormed (pointAt t (accumulatorRegion e.cpu).base))
    (rightS : WellFormed (pointAt s (snapshot c.cpu).base))
    (rightT : WellFormed (pointAt t (snapshot e.cpu).base)) :
    ∃ s' t' events, NativePath base c.borrowed s events s' ∧ NativePath base e.borrowed t events t' ∧
      RoundResult c s s' i ∧ RoundResult e t t' i ∧ WellFormed (pointAt s' (accumulatorRegion c.cpu).base) ∧
      WellFormed (pointAt t' (accumulatorRegion e.cpu).base) := by
  obtain ⟨s', t', events, left, right, _, ranL, ranR, resultL, resultR⟩ :=
    pairedRoundExact same prefixS prefixT i inputS inputT validS validT rightS rightT
  exact ⟨s', t', events, left, right, ranL, ranR, resultL.valid, resultR.valid⟩

#print axioms pairedRoundExact

#print axioms pairedRound

end Crypto.Ed25519.PointMul.X86_64
