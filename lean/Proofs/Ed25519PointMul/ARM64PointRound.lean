import Proofs.Ed25519PointMul.ARM64RoundSuffix

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey.ARM64
  (observeDecoded SelectInput selectPrefix selectPrefix_effect scalarSelected scalarAddress afterMulLatch mulLatch_effect)

abbrev DoubleCall (base : Word) := Crypto.Ed25519.PointDouble.ARM64.Invocation (base + BitVec.ofNat 64 doubleOffset)
abbrev AddCall (base : Word) := Crypto.Ed25519.PointAdd.ARM64.Invocation (base + BitVec.ofNat 64 addOffset)

structure ChildResult (s out : State) (isAdd : Bool) : Prop where
  pc : out.pc = s.pc + (if isAdd then 16 else 12)
  status : out.status = .Running
  sp : out.sp = s.sp
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  regs : ∀ i : Fin 12, Crypto.HMACSHA256.ARM64.savedRegister i.val ≠ .lr →
    out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  outside : ∀ p, ¬(Region.Contains ⟨s.sp - (if isAdd then 736 else 544), if isAdd then 736 else 544⟩ p) →
    ¬(Region.Contains ⟨s.sp + (if isAdd then 0 else 128), 128⟩ p) → out.mem.cells p = s.mem.cells p
  coords : (fields (pointAt out (s.sp + if isAdd then 0 else 128))).point =
    if isAdd then Crypto.Ed25519.PublicKey.add (fields (pointAt s (s.sp + 128))).point
      (fields (pointAt s (s.sp + 256))).point
    else Crypto.Ed25519.PublicKey.double (fields (pointAt s s.sp)).point
  valid : WellFormed (pointAt out (s.sp + if isAdd then 0 else 128))

structure DoubleRoundPath (base : Word) (s out : State) (child : DoubleCall base)
    (events : List InstructionObservation) : Prop where
  proof : ∃ childEvents,
    LinkedExecution (PointDouble.ARM64.image (base + BitVec.ofNat 64 doubleOffset)) child.cpu childEvents out ∧
      events = observeDecoded (mulDoubleArgs ++ [.bl doubleDelta]) s ++ childEvents
  returned : out.pc = child.cpu.readReg64 .lr

structure AddRoundPath (base : Word) (s out : State) (child : AddCall base)
    (events : List InstructionObservation) : Prop where
  proof : ∃ childEvents,
    LinkedExecution (PointAdd.ARM64.image (base + BitVec.ofNat 64 addOffset)) child.cpu childEvents out ∧
      events = observeDecoded (mulAddArgs ++ [.bl addDelta]) s ++ childEvents
  returned : out.pc = child.cpu.readReg64 .lr

set_option maxHeartbeats 1000000 in
theorem doublePath {base : Word} {s : State} (pc : s.pc = base + 208#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (child : DoubleCall base) (enter : child.cpu = doubleEntered s) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 1443 ∧ ChildResult s out false ∧ DoubleRoundPath base s out child events := by
  obtain ⟨setupEvents, setup, setupCount, setupTrace⟩ := doubleCall pc text live
  obtain ⟨out, events, run, count, value, frame, _⟩ := doubling child
  have args := doubleArguments s
  have path := widenImage run Routine.doublePoint (fun _ => rfl)
  rw [enter] at path
  have input : Crypto.Ed25519.PointDouble.ARM64.input child.cpu = pointAt s s.sp := by
    unfold Crypto.Ed25519.PointDouble.ARM64.input
      Crypto.Ed25519.PointDouble.ARM64.inputRegion Crypto.Ed25519.PointDouble.ARM64.pointAt pointAt
    rw [enter, args.x0, args.memory]
    simp
  have output : Crypto.Ed25519.PointDouble.ARM64.output child.cpu out = pointAt out (s.sp + 128#64) := by
    unfold Crypto.Ed25519.PointDouble.ARM64.output
      Crypto.Ed25519.PointDouble.ARM64.outputRegion Crypto.Ed25519.PointDouble.ARM64.pointAt pointAt
    rw [enter, args.x1]
    rfl
  refine ⟨out, _, setup.append path, ?_, ⟨?_, value.running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨events, run, by rw [setupTrace]⟩, value.link⟩⟩
  · rw [List.length_append, setupCount]
    omega
  · exact value.link.trans (congrArg (fun x : State => x.readReg64 .lr) enter |>.trans args.link)
  · exact value.stack.trans (congrArg State.sp enter |>.trans args.stack)
  · exact value.abi.vectors.trans ((congrArg State.vregs enter).trans rfl)
  · exact value.abi.fpsr.trans ((congrArg State.fpsr enter).trans rfl)
  · exact value.abi.threadPointer.trans ((congrArg State.tpidrEl0 enter).trans rfl)
  · intro i notLink
    rw [value.saved, enter]
    exact args.saved _ (by decide +revert) (by decide +revert) (by decide +revert) notLink
  · intro p outsideStack outsideResult
    have one := frame p
    unfold Crypto.Ed25519.PointDouble.ARM64.borrow Crypto.Ed25519.PointDouble.ARM64.stackRegion
      Crypto.Ed25519.PointDouble.ARM64.outputRegion at one
    rw [enter, args.stack, args.x1] at one
    exact (one (fun h => h.elim outsideStack outsideResult)).trans (congrArg (·.cells p) args.memory)
  · simpa only [input, output, Bool.false_eq_true, if_false] using value.coordinates
  · simpa only [output, Bool.false_eq_true, if_false] using value.valid

set_option maxHeartbeats 1000000 in
theorem addPath {base : Word} {s : State} (pc : s.pc = base + 220#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (child : AddCall base) (enter : child.cpu = addEntered s) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 1699 ∧ ChildResult s out true ∧ AddRoundPath base s out child events := by
  obtain ⟨setupEvents, setup, setupCount, setupTrace⟩ := addCall pc text live
  obtain ⟨out, events, run, count, value, frame, _⟩ := addition child
  have args := addArguments s
  have path := widenImage run Routine.addPoint (fun _ => rfl)
  rw [enter] at path
  have input : Crypto.Ed25519.PointAdd.ARM64.input child.cpu = pointAt s (s.sp + 128#64) := by
    unfold Crypto.Ed25519.PointAdd.ARM64.input
      Crypto.Ed25519.PointAdd.ARM64.inputRegion Crypto.Ed25519.PointAdd.ARM64.pointAt
    rw [enter, args.x0, args.memory]
    simp
  have right : Crypto.Ed25519.PointAdd.ARM64.rightInput child.cpu = pointAt s (s.sp + 256#64) := by
    unfold Crypto.Ed25519.PointAdd.ARM64.rightInput
      Crypto.Ed25519.PointAdd.ARM64.rightRegion pointAt
    rw [enter, args.x1, args.memory]
    rfl
  have output : Crypto.Ed25519.PointAdd.ARM64.output child.cpu out = pointAt out s.sp := by
    unfold Crypto.Ed25519.PointAdd.ARM64.output
      Crypto.Ed25519.PointAdd.ARM64.outputRegion Crypto.Ed25519.PointAdd.ARM64.pointAt
    rw [enter, args.x2 rfl]
  refine ⟨out, _, setup.append path, ?_, ⟨?_, value.running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨events, run, by rw [setupTrace]⟩, value.link⟩⟩
  · rw [List.length_append, setupCount]
    omega
  · exact value.link.trans (congrArg (fun x : State => x.readReg64 .lr) enter |>.trans args.link)
  · exact value.stack.trans (congrArg State.sp enter |>.trans args.stack)
  · exact value.abi.vectors.trans ((congrArg State.vregs enter).trans rfl)
  · exact value.abi.fpsr.trans ((congrArg State.fpsr enter).trans rfl)
  · exact value.abi.threadPointer.trans ((congrArg State.tpidrEl0 enter).trans rfl)
  · intro i notLink
    rw [value.saved, enter]
    exact args.saved _ (by decide +revert) (by decide +revert) (by decide +revert) notLink
  · intro p outsideStack outsideResult
    have one := frame p
    unfold Crypto.Ed25519.PointAdd.ARM64.borrow Crypto.Ed25519.PointAdd.ARM64.stackRegion
      Crypto.Ed25519.PointAdd.ARM64.outputRegion at one
    rw [enter, args.stack, args.x2 rfl] at one
    exact (one (fun h => h.elim outsideStack (by simpa using outsideResult))).trans
      (congrArg (·.cells p) args.memory)
  · change (fields (pointAt out (s.sp + 0#64))).point =
      Crypto.Ed25519.PublicKey.add (fields (pointAt s (s.sp + 128#64))).point
        (fields (pointAt s (s.sp + 256#64))).point
    rw [BitVec.add_zero, ← output, ← input, ← right]
    exact value.coordinates
  · change WellFormed (pointAt out (s.sp + 0#64))
    rw [BitVec.add_zero, ← output]
    exact value.valid

set_option maxHeartbeats 750000 in
set_option maxRecDepth 8192 in
theorem keepPoint {s out : State} {ptr : Word}
    (keep : ∀ i : Fin 128, out.mem.cells (ptr + BitVec.ofNat 64 i.val) =
      s.mem.cells (ptr + BitVec.ofNat 64 i.val)) : pointAt out ptr = pointAt s ptr := by
  apply Vector.ext
  intro i hi
  simp only [pointAt, Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (keep ⟨i, hi⟩))

theorem keepsInputFromDouble {s d : State} {point : PointBytes}
    (stackLow : 736 ≤ s.sp.toNat) (stackHigh : s.sp.toNat + 384 ≤ 2^64)
    (dr : ChildResult s d false) (input : pointAt s (s.sp + 256#64) = point) :
    pointAt d (d.sp + 256#64) = point := by
  rw [dr.sp, ← input]
  apply keepPoint
  intro k
  apply dr.outside
  · change ¬(Region.Contains ⟨s.sp - 544#64, 544⟩ (s.sp + 256#64 + BitVec.ofNat 64 k.val))
    unfold Region.Contains
    have lo : (544#64 : Word) ≤ s.sp := by change 544 ≤ s.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le lo, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num only [BitVec.toNat_ofNat]
    have h := k.isLt
    omega
  · change ¬(Region.Contains ⟨s.sp + 128#64, 128⟩ (s.sp + 256#64 + BitVec.ofNat 64 k.val))
    unfold Region.Contains
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num only [BitVec.toNat_ofNat]
    have h := k.isLt
    omega

set_option maxHeartbeats 1200000 in
theorem childCoordinates {s d a : State} {point : PointBytes}
    (stackLow : 736 ≤ s.sp.toNat) (stackHigh : s.sp.toNat + 384 ≤ 2^64)
    (dr : ChildResult s d false) (ar : ChildResult d a true)
    (input : pointAt s (s.sp + 256#64) = point) :
    (fields (pointAt a (a.sp + 128#64))).point = Crypto.Ed25519.PublicKey.double (fields (pointAt s s.sp)).point ∧
    (fields (pointAt a a.sp)).point =
      Crypto.Ed25519.PublicKey.add (fields (pointAt a (a.sp + 128#64))).point (fields point).point := by
  have dInput := keepsInputFromDouble stackLow stackHigh dr input
  have aDouble : pointAt a (a.sp + 128#64) = pointAt d (d.sp + 128#64) := by
    as_aux_lemma =>
      rw [ar.sp]
      apply keepPoint
      intro k
      apply ar.outside
      · change ¬(Region.Contains ⟨d.sp - 736#64, 736⟩ (d.sp + 128#64 + BitVec.ofNat 64 k.val))
        rw [dr.sp]
        unfold Region.Contains
        have lo : (736#64 : Word) ≤ s.sp := stackLow
        rw [BitVec.toNat_sub_of_le lo, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        norm_num only [BitVec.toNat_ofNat]
        have h := k.isLt
        omega
      · change ¬(Region.Contains ⟨d.sp + 0#64, 128⟩ (d.sp + 128#64 + BitVec.ofNat 64 k.val))
        rw [dr.sp, BitVec.add_zero]
        unfold Region.Contains
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        norm_num only [BitVec.toNat_ofNat]
        have h := k.isLt
        omega
  have doubled := dr.coords
  change (fields (pointAt d (s.sp + 128#64))).point =
    Crypto.Ed25519.PublicKey.double (fields (pointAt s s.sp)).point at doubled
  have mid : pointAt d (d.sp + 128#64) = pointAt d (s.sp + 128#64) :=
    congrArg (fun sp => pointAt d (sp + 128#64)) dr.sp
  have added := ar.coords
  change (fields (pointAt a (d.sp + 0#64))).point =
    Crypto.Ed25519.PublicKey.add (fields (pointAt d (d.sp + 128#64))).point
      (fields (pointAt d (d.sp + 256#64))).point at added
  constructor
  · exact (congrArg (fun p : PointBytes => (fields p).point) (aDouble.trans mid)).trans doubled
  · calc
      _ = (fields (pointAt a (d.sp + 0#64))).point :=
        congrArg (fun sp : Word => (fields (pointAt a sp)).point)
          (ar.sp.trans (BitVec.add_zero _).symm)
      _ = _ := added
      _ = _ := congrArg₂ (fun l r : PointBytes => Crypto.Ed25519.PublicKey.add
        (fields l).point (fields r).point) aDouble.symm dInput

set_option maxHeartbeats 1200000 in
/-- Two linked child calls and the native selector implement the descending
scalar-prefix transition. Workspace admission is supplied at the call sites. -/
theorem pointRound {base : Word} {s : State} {i : Fin 256}
    (pc : s.pc = base + 208#64) (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (stackLow : 736 ≤ s.sp.toNat) (stackHigh : s.sp.toNat + 384 ≤ 2^64)
    (doubleInvocation : ∃ c : DoubleCall base, c.cpu = doubleEntered s)
    (addInvocation : ∀ d, ChildResult s d false → ∃ c : AddCall base, c.cpu = addEntered d)
    (suffixInput : ∀ d a, ChildResult s d false → ChildResult d a true →
      a.mem.canRead (scalarAddress a) 1 = true ∧
      SelectInput (maskReady a) (!scalarSelected a))
    {point : PointBytes} {scalar : ScalarBytes} {good : WellFormed point}
    (scalarKnown : ∀ d a, ChildResult s d false → ChildResult d a true →
      scalarAt a (a.readReg64 .x20) = scalar)
    (input : pointAt s (s.sp + 256#64) = point)
    (previous : Prefix scalar point (pointAt s s.sp) good (255 - i.val)) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 3311 ∧
      out.sp = s.sp ∧ out.readReg64 .x21 = BitVec.ofNat 64 i.val - 1#64 ∧
      Prefix scalar point (pointAt out out.sp) good (256 - i.val) := by
  obtain ⟨c, enter⟩ := doubleInvocation
  obtain ⟨d, de, dp, dn, dr, _⟩ := doublePath pc text live c enter
  have dpc : d.pc = base + 220#64 := by rw [dr.pc, pc, BitVec.add_assoc]; rfl
  obtain ⟨c, enter⟩ := addInvocation d dr
  obtain ⟨a, ae, ap, an, ar, _⟩ := addPath dpc (dp.keeps_code text) dr.status c enter
  have apc : a.pc = base + 236#64 := by rw [ar.pc, dpc, BitVec.add_assoc]; rfl
  have asp : a.sp = s.sp := ar.sp.trans dr.sp
  have ai : a.readReg64 .x21 = BitVec.ofNat 64 i.val :=
    (ar.regs ⟨4, by decide⟩ (by decide)).trans ((dr.regs ⟨4, by decide⟩ (by decide)).trans index)
  obtain ⟨doubled, addedResult⟩ := childCoordinates stackLow stackHigh dr ar input
  obtain ⟨read, ready⟩ := suffixInput d a dr ar
  obtain ⟨se, spath, sn, _⟩ := suffixReplay apc (ap.keeps_code (dp.keeps_code text)) ar.status read ready i ai
  obtain ⟨outStack, outIndex, picked⟩ := localRound i ai read ready
  have next := prefix_next (scalar := scalar) (point := point) (acc := pointAt s s.sp)
    (doubled := pointAt a (a.sp + 128#64)) (added := pointAt a a.sp)
    (processed := 255 - i.val) (by omega) previous doubled addedResult
  rw [scalarKnown d a dr ar] at picked
  rw [show 255 - (255 - i.val) = i.val by omega] at next
  let out := afterMulLatch (selectPrefix (maskReady a) 16)
  refine ⟨out, de ++ (ae ++ se), dp.append (ap.append spath), ?_, outStack.trans asp, outIndex, ?_⟩
  · rw [List.length_append, List.length_append, sn]
    omega
  · rw [picked]
    rw [show 256 - i.val = 255 - i.val + 1 by omega]
    exact next

end Crypto.Ed25519.PointMul.ARM64
