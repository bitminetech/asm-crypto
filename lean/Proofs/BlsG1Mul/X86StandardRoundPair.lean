import Proofs.BlsG1Mul.X86StandardRoundSelection

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (G1 Fp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 750000

structure RoundPublic (s t : Cpu) : Prop where
  sp : s.regs.get .rsp = t.regs.get .rsp
  point : s.regs.get .rbp = t.regs.get .rbp
  scalar : s.regs.get .r13 = t.regs.get .r13

theorem RoundPublic.move {s t u v : Cpu} (same : RoundPublic s t)
    (a : StablePhase s u) (b : StablePhase t v) : RoundPublic u v :=
  ⟨a.sp.trans (same.sp.trans b.sp.symm),a.point.trans (same.point.trans b.point.symm),
    a.scalar.trans (same.scalar.trans b.scalar.symm)⟩

structure LoopPhase (s t : Cpu) : Prop where
  sp : t.regs.get .rsp = s.regs.get .rsp
  result : t.regs.get .rbx = s.regs.get .rbx
  point : t.regs.get .rbp = s.regs.get .rbp
  scalar : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14
  r15 : t.regs.get .r15 = s.regs.get .r15
  frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr →
    (byteView t.mem).cells addr = (byteView s.mem).cells addr

theorem LoopPhase.trans {s t u : Cpu} (a : LoopPhase s t) (b : LoopPhase t u) : LoopPhase s u := by
  refine ⟨b.sp.trans a.sp,b.result.trans a.result,b.point.trans a.point,b.scalar.trans a.scalar,
    b.r14.trans a.r14,b.r15.trans a.r15,?_⟩
  intro p away
  exact (b.frame p (by rwa [a.sp])).trans (a.frame p away)

theorem RoundPublic.move_loop {s t u v : Cpu} (same : RoundPublic s t)
    (a : LoopPhase s u) (b : LoopPhase t v) : RoundPublic u v :=
  ⟨a.sp.trans (same.sp.trans b.sp.symm),a.point.trans (same.point.trans b.point.symm),
    a.scalar.trans (same.scalar.trans b.scalar.symm)⟩

structure RoundPost (base : Val) (s t : Cpu) (i : Fin 256) (p acc : G1 Fp) : Prop where
  pc : t.rip = if 0 < i.val then base+196#64 else base+493#64
  live : t.ms = none
  counter : t.regs.get .r12 = BitVec.ofNat 64 i.val-1#64
  loop : LoopPhase s t
  point : pointValue (byteView t.mem) (t.regs.get .rsp) =
    coordinates (Crypto.BlsG1Mul.round (readLimbs s.mem (s.regs.get .r13)).value i.val p acc)

private theorem latch_phase {base : Val} {s t : Cpu} {i : Fin 256}
    (step : StablePhase s t) (latch : LatchFacts base i t (execute latch t)) :
    LoopPhase s (execute Crypto.BlsG1Mul.Standard.X86_64.latch t) := by
  refine ⟨(latch.stable .rsp (by decide)).trans step.sp,
    (latch.stable .rbx (by decide)).trans (step.saved 0),
    (latch.stable .rbp (by decide)).trans step.point,
    (latch.stable .r13 (by decide)).trans step.scalar,
    (latch.stable .r14 (by decide)).trans (step.saved 4),
    (latch.stable .r15 (by decide)).trans (step.saved 5),?_⟩
  intro p away
  rw [latch.mem]
  exact step.frame p away

def selectionCount := (onePhase false).length + (onePhase true).length + zeroPrep.length +
  inspect.length + maskInstructions.length + 18 * selectRound.length

def roundCount := doubleSiteCount + selectionCount + addSiteCount + latch.length

private theorem round_trace_count (ops : List Instr) (s : Cpu) :
    (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace,List.length_cons,ih]

private theorem select_trace_count (s : Cpu) (n : Nat) :
    (selectTrace s n).length = n * selectRound.length := by
  induction n with
  | zero => simp [selectTrace]
  | succ k ih => simp only [selectTrace,List.length_append,round_trace_count,ih,Nat.succ_mul]

private theorem selection_trace_count (s : Cpu) :
    (roundInfinityTrace s ++ preparedSelectorTrace (roundInfinity s)).length = selectionCount := by
  simp only [selectionCount,roundInfinityTrace,preparedSelectorTrace,List.length_append,round_trace_count,select_trace_count]
  omega

theorem round_pair {base : Val} {authS authT : Authority} (s t : Cpu) (i : Fin 256)
    (siteS : Site base authS s 196#64) (siteT : Site base authT t 196#64)
    (resS : RoundResources base authS s) (resT : RoundResources base authT t)
    (idxS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (idxT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (p q a b : G1 Fp)
    (pointS : pointValue (byteView s.mem) (s.regs.get .rbp) = coordinates p)
    (pointT : pointValue (byteView t.mem) (t.regs.get .rbp) = coordinates q)
    (accS : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates a)
    (accT : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates b)
    (same : RoundPublic s t) :
    ∃ x y events, LinkedReplay (family base) authS s events x ∧ LinkedReplay (family base) authT t events y ∧
      RoundPost base s x i p a ∧ RoundPost base t y i q b ∧ events.length = roundCount := by
  obtain ⟨dS,dT,head,headS,headT,postS,postT,lenD⟩ :=
    DoubleChild.pair s t a b siteS siteT resS.doubleImage resT.doubleImage resS.doublePool resT.doublePool
      resS.doubleTarget (resS.canonical 213 (by decide +kernel)) accS accT same.sp
  have ds := postS.stablePhase
  have dt := postT.stablePhase
  have rdS := resources_move resS ds.sp ds.point ds.scalar ds.frame
  have rdT := resources_move resT dt.sp dt.point dt.scalar dt.frame
  have sdS := rdS.site postS.pc postS.live
  have sdT := rdT.site postT.pc postT.live
  have diS := ds.counter.trans idxS
  have diT := dt.counter.trans idxT
  obtain ⟨selS,chosenS⟩ := select_after_infinity dS i sdS rdS diS p a.double
    ((point_preserved resS ds.point ds.frame).trans pointS) (by simpa only [ds.sp] using postS.output)
  obtain ⟨selT,chosenT⟩ := select_after_infinity dT i sdT rdT diT q b.double
    ((point_preserved resT dt.point dt.frame).trans pointT) (by simpa only [dt.sp] using postT.output)
  let cS := preparedSelector (roundInfinity dS)
  let cT := preparedSelector (roundInfinity dT)
  let addS := if (readLimbs dS.mem (dS.regs.get .r13)).value.testBit i.val then p else G1.zero
  let addT := if (readLimbs dT.mem (dT.regs.get .r13)).value.testBit i.val then q else G1.zero
  have saS := chosenS.stable
  have saT := chosenT.stable
  have rcS := resources_move rdS saS.sp saS.point saS.scalar saS.frame
  have rcT := resources_move rdT saT.sp saT.point saT.scalar saT.frame
  have sameD := same.move ds dt
  have sameC := sameD.move saS saT
  have selPublic := selection_public i sdS sdT rdS rdT diS diT sameD.sp sameD.point sameD.scalar
  obtain ⟨aS,aT,middle,middleS,middleT,outS,outT,lenA⟩ :=
    AddChild.pair cS cT a.double addS b.double addT (rcS.site chosenS.pc chosenS.live) (rcT.site chosenT.pc chosenT.live)
      rcS.addImage rcT.addImage rcS.addPool rcT.addPool rcS.addTarget (rcS.canonical 483 (by decide +kernel))
      (by rw [show cS.regs.get .rsp = dS.regs.get .rsp from saS.sp]; exact chosenS.doubled) (by rw [show cT.regs.get .rsp = dT.regs.get .rsp from saT.sp]; exact chosenT.doubled)
      (by rw [show cS.regs.get .rsp = dS.regs.get .rsp from saS.sp]; exact chosenS.choice) (by rw [show cT.regs.get .rsp = dT.regs.get .rsp from saT.sp]; exact chosenT.choice) sameC.sp
  have bodyS := (ds.trans saS).trans outS.stablePhase
  have bodyT := (dt.trans saT).trans outT.stablePhase
  have raS := resources_move resS bodyS.sp bodyS.point bodyS.scalar bodyS.frame
  have raT := resources_move resT bodyT.sp bodyT.point bodyT.scalar bodyT.frame
  obtain ⟨lastS,latchS⟩ := latch_replay aS i (raS.site outS.pc outS.live)
    (bodyS.counter.trans idxS) (raS.canonical 196 (by decide +kernel))
  obtain ⟨lastT,latchT⟩ := latch_replay aT i (raT.site outT.pc outT.live)
    (bodyT.counter.trans idxT) (raT.canonical 196 (by decide +kernel))
  have tailPublic := latch_public (outS.pc.trans outT.pc.symm) outS.live outT.live
  have holdS := latch_phase bodyS latchS
  have holdT := latch_phase bodyT latchT
  refine ⟨execute latch aS,execute latch aT,((head ++ _) ++ middle) ++ parentTrace latch aS,
    ((headS.append selS).append middleS).append lastS,?_,
    ⟨latchS.pc,latchS.live,latchS.counter,holdS,?_⟩,⟨latchT.pc,latchT.live,latchT.counter,holdT,?_⟩,?_⟩
  · rw [selPublic,tailPublic]
    exact ((headT.append selT).append middleT).append lastT
  · have stack : (execute latch aS).regs.get .rsp = cS.regs.get .rsp :=
      (latchS.stable .rsp (by decide)).trans outS.sp
    rw [stack,latchS.mem,outS.output]
    unfold addS Crypto.BlsG1Mul.round
    rw [scalar_preserved resS ds.scalar ds.frame]
  · have stack : (execute latch aT).regs.get .rsp = cT.regs.get .rsp :=
      (latchT.stable .rsp (by decide)).trans outT.sp
    rw [stack,latchT.mem,outT.output]
    unfold addT Crypto.BlsG1Mul.round
    rw [scalar_preserved resT dt.scalar dt.frame]

  · rw [List.length_append,List.length_append,List.length_append,lenD,lenA,selection_trace_count,round_trace_count]; rfl

#print axioms round_pair
end Crypto.BlsG1Mul.Standard.X86_64
