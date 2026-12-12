import Proofs.Ed25519PublicKey.ARM64QualifiedEncodePaired
import Proofs.Ed25519PublicKey.ARM64QualifiedMulPaired
import Proofs.Ed25519PublicKey.ARM64QualifiedWrapperTrace
import Proofs.Ed25519PublicKey.ARM64QualifiedValue
import Proofs.Ed25519PublicKey.ARM64QualifiedReturn

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view_sp)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister stack_mask read64_eq_of_cells)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def SameShared (profile : Expand.ARM64.LinkProfile) (base : Word) (s latest : State) : Prop :=
  ∀ p, (scope profile base s).shared p → latest.mem.cells p = s.mem.cells p

theorem Scheduled.sameShared {profile base root s out tick events}
    {env : BorrowEnvironment (scope profile base root) (fun _ => True)}
    (run : Scheduled env tick s events out) (layout : Layout profile base root)
    (owned : ∀ e ∈ events, CallAccess (scope profile base root) (observedAccessEvent e)) :
    ∀ p, (scope profile base root).shared p → out.mem.cells p = s.mem.cells p := by
  intro p h
  exact run.keepsCells p (.inl h) (fun ev present writes => layout.sharedSeparate p h (owned ev present |>.2.1 p writes))

theorem Scheduled.localLazy {profile base s out tick events}
    {env : BorrowEnvironment (scope profile base s) (fun _ => True)}
    (run : Scheduled env tick s events out) (layout : Layout profile base s)
    (p : Word) (held : (scope profile base s).shared p ∨ (frame s).Contains p) :
    out.mem.isLazyFree p = s.mem.isLazyFree p := by
  have stays := (run.keepsGrants p (held.imp id (fun h => .inl h))).2
  have a := layout.read p held
  have b := stays a
  simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at a b
  exact b.2.1.trans a.2.1.symm

private theorem readShared {profile base s latest} (same : SameShared profile base s latest)
    {p : Word} (held : (scope profile base s).shared p) : latest.mem.read8 p = s.mem.read8 p :=
  read8_of_cell p (same p held)

private theorem savedInside {profile base s} (layout : Layout profile base s) (i : Fin 12) (j : Fin 8) :
    (frame s).Contains (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) :=
  sliceInside layout (by decide : 1408 + 96 ≤ 1504) _ (savedSlot_member layout i j)

private theorem savedNotInSlice {profile base s} (layout : Layout profile base s) {n len : Nat}
    (fits : n + len ≤ 1408) (i : Fin 12) (j : Fin 8) :
    ¬(regionSlice (frame s) n len).Contains (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) :=
  fun h => regionSlices_disjoint (frame s) n len 1408 96 layout.frameValid fits
    (by change _ ≤ 1504; decide) _ ⟨h, savedSlot_member layout i j⟩

private theorem savedNoWritesExpand {profile base s entered} (layout : Layout profile base s)
    (args : ExpandEntryABI base s entered) (i : Fin 12) (j : Fin 8) :
    ¬(expandMemory profile base entered).scope.exclusive
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  obtain ⟨subframe, output, _⟩ := expandRegions args (profile := profile)
  change ¬((expandMemory profile base entered).output.Contains _ ∨ (expandMemory profile base entered).frame.Contains _)
  rw [output, subframe]
  exact fun h => h.elim (savedNotInSlice layout (by decide : 1216 + 64 ≤ 1408) i j)
    (savedNotInSlice layout (by decide : 0 + 1216 ≤ 1408) i j)

private theorem savedNoWritesMul {profile base s before entered} (layout : Layout profile base s)
    (args : MulArguments base before entered) (stack : before.sp = s.sp - 288#64) (i : Fin 12) (j : Fin 8) :
    ¬(PointMul.ARM64.borrow (mulBase base) entered).exclusive
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  obtain ⟨subframe, output, _, _⟩ := mulRegions args stack
  change ¬((PointMul.ARM64.stackRegion entered).Contains _ ∨ (PointMul.ARM64.outputPoint entered).Contains _)
  rw [subframe, output]
  exact fun h => h.elim (savedNotInSlice layout (by decide : 0 + 1216 ≤ 1408) i j)
    (savedNotInSlice layout (by decide : 1280 + 128 ≤ 1408) i j)

private theorem savedNoWritesEncode {profile base s before entered} (layout : Layout profile base s)
    (args : EncodeArguments base before entered) (stack : before.sp = s.sp - 288#64)
    (destination : before.readReg64 .x19 = s.readReg64 .x1) (i : Fin 12) (j : Fin 8) :
    ¬(PointEncode.ARM64.borrow (encodeBase base) entered).exclusive
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  obtain ⟨subframe, _, output⟩ := encodeRegions args stack destination
  change ¬((PointEncode.ARM64.stackRegion entered).Contains _ ∨ (PointEncode.ARM64.outputRegion entered).Contains _)
  rw [subframe, output]
  exact fun h => h.elim (savedNotInSlice layout (by decide : 768 + 448 ≤ 1408) i j)
    (fun hit => layout.stackOutput _ ⟨savedInside layout i j, hit⟩)

private theorem preparedReturn {profile base s encoded tick events}
    {env : BorrowEnvironment (scope profile base s) (fun _ => True)}
    (layout : Layout profile base s) (run : Scheduled env tick s events encoded)
    (stack : encoded.sp = s.sp - 288#64)
    (saved : ∀ i : Fin 12, encoded.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val)) :
    PublicKeySavedFrame s (markPublicKeyResult encoded) := by
  have markedSP : (markPublicKeyResult encoded).sp = s.sp - 288#64 := stack
  have top : (markPublicKeyResult encoded).sp + 192#64 = s.sp - 96#64 := by
    rw [markedSP]
    bv_omega
  have lower : (96#64 : Word).toNat ≤ s.sp.toNat := Nat.le_trans (by decide : 96 ≤ 1504) layout.enough
  have align : (s.sp - 96#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le lower]
    change (s.sp.toNat - 96) % 16 = 0
    have := layout.stackAligned
    omega
  refine ⟨markedSP, ?_, ?_, ?_⟩
  · rw [top]
    exact beq_iff_eq.mpr (stack_mask _ align)
  · intro i
    rw [top]
    apply caller_read_of_bytes
    intro j small
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
    have held := savedInside layout i ⟨j, small⟩
    exact (run.keepsGrants p (.inr (.inl held))).2 (layout.read p (.inr held))
  · intro i
    rw [top]
    exact saved i

private theorem ownAppend {sc : BorrowScope} {a b : List InstructionObservation}
    (left : ∀ e ∈ a, CallAccess sc (observedAccessEvent e))
    (right : ∀ e ∈ b, CallAccess sc (observedAccessEvent e)) :
    ∀ e ∈ a ++ b, CallAccess sc (observedAccessEvent e) :=
  fun e seen => (List.mem_append.mp seen).elim (left e) (right e)

structure Closure (profile : Expand.ARM64.LinkProfile) (base : Word) (s : State) : Prop where
  wrapper : ∀ t, SameShared profile base s t → (program base).CodeLoaded t.mem
  expand : ∀ t, SameShared profile base s t →
    (Expand.ARM64.expandProgram profile (expandBase base)).CodeLoaded (expandView profile base t)
  sha : ∀ t, SameShared profile base s t →
    Crypto.SHA512Blocks.ARM64.Caller.LinkedImage
      (Expand.ARM64.shaBase profile (expandBase base)) (expandView profile base t)
  multiply : ∀ t, SameShared profile base s t → MulImage base t
  encode : ∀ t, SameShared profile base s t → EncodeImage base t
  literal : (basePointRegion base).Valid ∧ ∀ i : Fin 128,
    s.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) = basePointBytes[i.val].toBitVec

structure Call (profile : Expand.ARM64.LinkProfile) (base : Word) where
  cpu : State
  seed : Vector UInt8 32
  entry : cpu.pc = base
  live : cpu.status = .Running
  layout : Layout profile base cpu
  code : Closure profile base cpu
  seedValue : ∀ i : Fin 32, cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 i.val) =
    seed[i.val].toBitVec

structure Result {profile base} (call : Call profile base) (out : State) : Prop where
  abi : PublicKeyABI call.cpu out
  context : Qualified.context out = Qualified.context call.cpu
  output : FePow.ARM64.fieldAt out (call.cpu.readReg64 .x1) = rfcPublicKey call.seed
  shared : SameShared profile base call.cpu out

def bound : Nat := 12 + 35393 + 4 + 847701 + 3 + PointEncode.ARM64.instructionBound + 9

attribute [local irreducible] expandInvocation mulInvocation encodeInvocation

theorem composedResult {profile base} (call : Call profile base)
    (env : BorrowEnvironment (scope profile base call.cpu) (fun _ => True)) :
    ∃ out events, Scheduled env 0 call.cpu events out ∧ Result call out ∧ events.length ≤ bound ∧
      ∀ e ∈ events, CallAccess (scope profile base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have atRoot := call.layout.opening call.entry call.live (call.code.wrapper s (fun _ _ => rfl))
  obtain ⟨opened, a, pathA, expandArgs, lenA, sharedA, saved, ownA, _⟩ :=
    scheduledOpening call.layout atRoot env
  have seedBytes (i : Fin 32) : opened.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = call.seed[i.val].toBitVec := by
    have here := caller_region_contains_offset (seedRegion s) call.layout.seedValid i.val i.isLt
    exact (readShared sharedA (.inr (.inl here))).trans (call.seedValue i)
  let expand := expandInvocation call.layout expandArgs call.seed seedBytes
    (fun p held => (pathA.keepsGrants p held).1) (pathA.localLazy call.layout)
    (call.code.expand opened sharedA) (call.code.sha opened sharedA)
  have startExpand : expand.cpu = opened := by unfold expand expandInvocation; rfl
  have seedExpand : expand.seed = call.seed := by unfold expand expandInvocation; rfl
  obtain ⟨expanded, b, frameB, lenB, valueB, childB, ownB⟩ :=
    expandStage call.layout expandArgs expand startExpand env (0 + a.length)
  have pathB : Scheduled env (0 + a.length) opened b expanded := by
    simpa only [startExpand] using Scheduled.ofExpand (frameB 0#32)
  have pathAB := pathA.append pathB
  have ownAB := ownAppend ownA ownB
  have sharedAB := pathAB.sameShared call.layout ownAB
  have returnedB : expanded.pc = base + 48#64 :=
    valueB.abi.returnPC.trans ((congrArg (fun st : State => st.readReg64 .lr) startExpand).trans expandArgs.link)
  have stackB : expanded.sp = s.sp - 288#64 :=
    valueB.abi.stack.trans ((congrArg State.sp startExpand).trans expandArgs.sp)
  have destinationB : expanded.readReg64 .x19 = s.readReg64 .x1 :=
    (valueB.abi.saved ⟨2, by decide⟩).trans
      ((congrArg (fun st : State => st.readReg64 .x19) startExpand).trans expandArgs.savedOutput)
  obtain ⟨middle, c, pathC, mulArgs, lenC, holdC, ownC, _⟩ :=
    scheduledMulDispatch ⟨returnedB, valueB.abi.live, call.code.wrapper expanded sharedAB⟩ env (0 + (a ++ b).length)
  have pathABC := pathAB.append pathC
  have ownABC := ownAppend ownAB ownC
  have sharedABC := pathABC.sameShared call.layout ownABC
  have literal (i : Fin 128) : middle.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec := by
    have here := caller_region_contains_offset (basePointRegion base) call.code.literal.1 i.val i.isLt
    exact (readShared sharedABC (.inr (.inr (.inl here)))).trans (call.code.literal.2 i)
  have pointValid : PointEncode.WellFormed (PointAdd.ARM64.pointAt middle (PointMul.ARM64.inputPoint middle).base) := by
    rw [mulUsesBasePoint mulArgs literal]
    exact basePointBytes_formed
  let mul := mulInvocation call.layout mulArgs stackB (call.code.multiply middle sharedABC) pointValid
    (fun p held => (pathABC.keepsGrants p held).1) (pathABC.localLazy call.layout)
  have startMul : mul.cpu = middle := by unfold mul mulInvocation; rfl
  let beginMul := 0 + ((a ++ b) ++ c).length
  obtain ⟨multiplied, d, nativeD, _, lenD, valueD, childD, ownD⟩ :=
    multiplyStage call.layout mulArgs stackB mul startMul env beginMul
  have pathD : Scheduled env beginMul middle d multiplied := by
    simpa only [Nat.add_zero, startMul] using
      Scheduled.ofMul (mulScope call.layout mulArgs stackB mul startMul) env beginMul nativeD
  have pathABCD := pathABC.append pathD
  have ownABCD := ownAppend ownABC ownD
  have sharedABCD := pathABCD.sameShared call.layout ownABCD
  have mulSP : multiplied.sp = middle.sp := valueD.abi.stack.trans (congrArg State.sp startMul)
  have stackD : multiplied.sp = s.sp - 288#64 := mulSP.trans (mulArgs.stack.trans stackB)
  have returnD : multiplied.pc = base + 64#64 :=
    valueD.returns.pc.trans ((congrArg (fun st : State => st.readReg64 .lr) startMul).trans mulArgs.link)
  have destinationD : multiplied.readReg64 .x19 = s.readReg64 .x1 :=
    (valueD.returns.saved ⟨2, by decide⟩).trans
      ((congrArg (fun st : State => st.readReg64 .x19) startMul).trans
        (mulArgs.savedOutput.trans destinationB))
  obtain ⟨entered, e, pathE, encodeArgs, lenE, holdE, ownE, _⟩ :=
    scheduledEncodeDispatch ⟨returnD, valueD.returns.live, call.code.wrapper multiplied sharedABCD⟩ env
      (0 + (((a ++ b) ++ c) ++ d).length)
  have pathABCDE := pathABCD.append pathE
  have ownABCDE := ownAppend ownABCD ownE
  have sharedABCDE := pathABCDE.sameShared call.layout ownABCDE
  have scalarKept (i : Fin 32) : middle.mem.read8 (expanded.sp + BitVec.ofNat 64 i.val) =
      expanded.mem.read8 (expanded.sp + BitVec.ofNat 64 i.val) := by
    obtain ⟨_, _, slot, _⟩ := mulRegions mulArgs stackB
    have fit : (scalarSlot s).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _
      call.layout.frameValid (by change _ ≤ 1504; decide)
    have within := caller_region_contains_offset (scalarSlot s) fit i.val i.isLt
    rw [← slot] at within
    change (PointMul.ARM64.inputScalar middle).Contains (middle.readReg64 .x0 + BitVec.ofNat 64 i.val) at within
    rw [mulArgs.scalar] at within
    apply read8_of_cell
    apply holdC _ (.inr (.inl _))
    rw [slot] at within
    exact sliceInside call.layout (by decide : 1216 + 32 ≤ 1504) _ within
  have pointKept (i : Fin 128) : entered.mem.read8 (multiplied.sp + 64#64 + BitVec.ofNat 64 i.val) =
      multiplied.mem.read8 (multiplied.sp + 64#64 + BitVec.ofNat 64 i.val) := by
    obtain ⟨_, slot, _⟩ := encodeRegions encodeArgs stackD destinationD
    have fit : (pointSlot s).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _
      call.layout.frameValid (by change _ ≤ 1504; decide)
    have within := caller_region_contains_offset (pointSlot s) fit i.val i.isLt
    rw [← slot] at within
    change (PointEncode.ARM64.inputRegion entered).Contains (entered.readReg64 .x0 + BitVec.ofNat 64 i.val) at within
    rw [encodeArgs.point, slot] at within
    apply read8_of_cell
    exact holdE _ (.inr (.inl (sliceInside call.layout (by decide : 1280 + 128 ≤ 1504) _ within)))
  have pointFromMul := mulFeedsEncode mulArgs mulSP encodeArgs pointKept
  have encodeValid : PointEncode.WellFormed (PointEncode.ARM64.pointAt entered) := by
    rw [pointFromMul, ← startMul]
    exact valueD.value.choose
  let encode := encodeInvocation call.layout encodeArgs stackD destinationD
    (call.code.encode entered sharedABCDE) encodeValid
    (fun p held => (pathABCDE.keepsGrants p held).1) (pathABCDE.localLazy call.layout)
  have startEncode : encode.cpu = entered := by unfold encode encodeInvocation; rfl
  let beginEncode := 0 + ((((a ++ b) ++ c) ++ d) ++ e).length
  obtain ⟨encoded, f, nativeF, _, lenF, valueF, childF, ownF⟩ :=
    encodeStage call.layout encodeArgs stackD destinationD encode startEncode env beginEncode
  have pathF : Scheduled env beginEncode entered f encoded := by
    simpa only [Nat.add_zero, startEncode] using
      Scheduled.ofEncode (encodeScope call.layout encodeArgs stackD destinationD encode startEncode) env beginEncode nativeF
  have pathABCDEF := pathABCDE.append pathF
  have ownABCDEF := ownAppend ownABCDE ownF
  have sharedABCDEF := pathABCDEF.sameShared call.layout ownABCDEF
  have result := nativeValuesAgree expand (startExpand.symm ▸ expandArgs) valueB mul startMul mulArgs valueD
    encode startEncode encodeArgs valueF literal scalarKept pointKept
  have key : FePow.ARM64.fieldAt encoded (s.readReg64 .x1) = rfcPublicKey call.seed := by
    rw [startEncode, show (PointEncode.ARM64.outputRegion entered).base = entered.readReg64 .x1 from rfl,
      encodeArgs.result, destinationD, seedExpand] at result
    exact result
  have stackF : encoded.sp = s.sp - 288#64 :=
    valueF.abi.stack.trans ((congrArg State.sp startEncode).trans (encodeArgs.stack.trans stackD))
  have returnF : encoded.pc = base + 76#64 :=
    valueF.returns.trans ((congrArg (fun st : State => st.readReg64 .lr) startEncode).trans encodeArgs.link)
  have savedF (i : Fin 12) : encoded.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [← saved i]
    apply read64_eq_of_cells
    intro j
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have held : (scope profile base s).protected p := .inr (.inl (savedInside call.layout i j))
    have fUntouched : encoded.mem.cells p = entered.mem.cells p := by
      apply pathF.keepsCells p held
      exact fun ev seen written => savedNoWritesEncode call.layout encodeArgs stackD destinationD i j
        (startEncode ▸ (childF ev seen |>.2.1 p written))
    have dUntouched : multiplied.mem.cells p = middle.mem.cells p := by
      apply pathD.keepsCells p held
      exact fun ev seen written => savedNoWritesMul call.layout mulArgs stackB i j
        (startMul ▸ (childD ev seen |>.2.1 p written))
    have bUntouched : expanded.mem.cells p = opened.mem.cells p := by
      apply pathB.keepsCells p held
      exact fun ev seen written => savedNoWritesExpand call.layout expandArgs i j
        (startExpand ▸ (childB ev seen |>.2.1 p written))
    exact fUntouched.trans ((holdE p held).trans (dUntouched.trans ((holdC p held).trans bUntouched)))
  obtain ⟨out, g, pathG, abi, lenG, holdG, ownG, _⟩ :=
    scheduledReturn call.layout call.live ⟨returnF, valueF.live, call.code.wrapper encoded sharedABCDEF⟩
      env (0 + (((((a ++ b) ++ c) ++ d) ++ e) ++ f).length)
      (preparedReturn call.layout pathABCDEF stackF savedF)
  have path := pathABCDEF.append pathG
  have owned := ownAppend ownABCDEF ownG
  refine ⟨out, _, path, ⟨abi, path.context (abi.live.trans call.live), ?_, path.sameShared call.layout owned⟩, ?_, owned⟩
  · apply Eq.trans _ key
    apply FePow.ARM64.field_eq_of_cells
    intro i
    exact holdG _ (.inr (.inr (caller_region_contains_offset (outputRegion s) call.layout.outputValid i.val i.isLt)))
  · simp only [List.length_append, bound]
    omega

structure SamePublic {profile base} (callL callR : Call profile base) : Prop where
  stack : callL.cpu.sp = callR.cpu.sp
  seed : callL.cpu.readReg64 .x0 = callR.cpu.readReg64 .x0
  destination : callL.cpu.readReg64 .x1 = callR.cpu.readReg64 .x1
  link : callL.cpu.readReg64 .lr = callR.cpu.readReg64 .lr

set_option maxHeartbeats 12000000 in
theorem composedPaired {profile base} {callL callR : Call profile base} (same : SamePublic callL callR)
    (envL : BorrowEnvironment (scope profile base callL.cpu) (fun _ => True))
    (envR : BorrowEnvironment (scope profile base callR.cpu) (fun _ => True)) :
    ∃ outL outR events, Scheduled envL 0 callL.cpu events outL ∧ Scheduled envR 0 callR.cpu events outR := by
  let sL := callL.cpu
  have atRootL := callL.layout.opening callL.entry callL.live (callL.code.wrapper sL (fun _ _ => rfl))
  obtain ⟨openedL, openL, pathAL, expandArgsL, lenAL, sharedAL, savedL, ownAL, openingShapeL⟩ :=
    scheduledOpening callL.layout atRootL envL
  let sR := callR.cpu
  have atRootR := callR.layout.opening callR.entry callR.live (callR.code.wrapper sR (fun _ _ => rfl))
  obtain ⟨openedR, openR, pathAR, expandArgsR, lenAR, sharedAR, savedR, ownAR, openingShapeR⟩ :=
    scheduledOpening callR.layout atRootR envR

  have aEq : openL = openR := by
    rw [openingShapeL, openingShapeR]
    exact openingEvents_public (openingView callL.layout atRootL) (openingView callR.layout atRootR)
      ((view_sp _ _).trans (same.stack.trans (view_sp _ _).symm))
  rw [← aEq] at pathAR ownAR
  let a := openL
  have seedBytesL (i : Fin 32) : openedL.mem.read8 (sL.readReg64 .x0 + BitVec.ofNat 64 i.val) = callL.seed[i.val].toBitVec := by
    have here := caller_region_contains_offset (seedRegion sL) callL.layout.seedValid i.val i.isLt
    exact (readShared sharedAL (.inr (.inl here))).trans (callL.seedValue i)
  let expandL := expandInvocation callL.layout expandArgsL callL.seed seedBytesL
    (fun p held => (pathAL.keepsGrants p held).1) (pathAL.localLazy callL.layout)
    (callL.code.expand openedL sharedAL) (callL.code.sha openedL sharedAL)
  have startExpandL : expandL.cpu = openedL := by unfold expandL expandInvocation; rfl
  have seedBytesR (i : Fin 32) : openedR.mem.read8 (sR.readReg64 .x0 + BitVec.ofNat 64 i.val) = callR.seed[i.val].toBitVec := by
    have here := caller_region_contains_offset (seedRegion sR) callR.layout.seedValid i.val i.isLt
    exact (readShared sharedAR (.inr (.inl here))).trans (callR.seedValue i)
  let expandR := expandInvocation callR.layout expandArgsR callR.seed seedBytesR
    (fun p held => (pathAR.keepsGrants p held).1) (pathAR.localLazy callR.layout)
    (callR.code.expand openedR sharedAR) (callR.code.sha openedR sharedAR)
  have startExpandR : expandR.cpu = openedR := by unfold expandR expandInvocation; rfl

  obtain ⟨expandedL, expandedR, b, _, frameBL, frameBR, valueBL, valueBR, childBL, childBR⟩ :=
    expandPaired callL.layout callR.layout expandArgsL expandArgsR expandL expandR startExpandL startExpandR
      same.stack same.seed envL envR (0 + a.length)
  have ownBL := fun ev seen => (expandScope callL.layout expandArgsL expandL startExpandL).access (childBL ev seen)
  have ownBR := fun ev seen => (expandScope callR.layout expandArgsR expandR startExpandR).access (childBR ev seen)
  have pathBL : Scheduled envL (0 + a.length) openedL b expandedL := by
    simpa only [startExpandL] using Scheduled.ofExpand (frameBL 0#32)
  have pathABL := pathAL.append pathBL
  have ownABL := ownAppend ownAL ownBL
  have sharedABL := pathABL.sameShared callL.layout ownABL
  have returnedBL : expandedL.pc = base + 48#64 :=
    valueBL.abi.returnPC.trans ((congrArg (fun st : State => st.readReg64 .lr) startExpandL).trans expandArgsL.link)
  have stackBL : expandedL.sp = sL.sp - 288#64 :=
    valueBL.abi.stack.trans ((congrArg State.sp startExpandL).trans expandArgsL.sp)
  have destinationBL : expandedL.readReg64 .x19 = sL.readReg64 .x1 :=
    (valueBL.abi.saved ⟨2, by decide⟩).trans
      ((congrArg (fun st : State => st.readReg64 .x19) startExpandL).trans expandArgsL.savedOutput)
  have pathBR : Scheduled envR (0 + a.length) openedR b expandedR := by
    simpa only [startExpandR] using Scheduled.ofExpand (frameBR 0#32)
  have pathABR := pathAR.append pathBR
  have ownABR := ownAppend ownAR ownBR
  have sharedABR := pathABR.sameShared callR.layout ownABR
  have returnedBR : expandedR.pc = base + 48#64 :=
    valueBR.abi.returnPC.trans ((congrArg (fun st : State => st.readReg64 .lr) startExpandR).trans expandArgsR.link)
  have stackBR : expandedR.sp = sR.sp - 288#64 :=
    valueBR.abi.stack.trans ((congrArg State.sp startExpandR).trans expandArgsR.sp)
  have destinationBR : expandedR.readReg64 .x19 = sR.readReg64 .x1 :=
    (valueBR.abi.saved ⟨2, by decide⟩).trans
      ((congrArg (fun st : State => st.readReg64 .x19) startExpandR).trans expandArgsR.savedOutput)
  obtain ⟨middleL, dispatchL, pathCL, mulArgsL, lenCL, holdCL, ownCL, mulShapeL⟩ :=
    scheduledMulDispatch ⟨returnedBL, valueBL.abi.live, callL.code.wrapper expandedL sharedABL⟩ envL (0 + (a ++ b).length)
  obtain ⟨middleR, dispatchR, pathCR, mulArgsR, lenCR, holdCR, ownCR, mulShapeR⟩ :=
    scheduledMulDispatch ⟨returnedBR, valueBR.abi.live, callR.code.wrapper expandedR sharedABR⟩ envR (0 + (a ++ b).length)

  have cEq : dispatchL = dispatchR := by
    rw [mulShapeL, mulShapeR]
    exact multiplyEvents_public (returnedBL.trans returnedBR.symm)
      ((view_sp _ _).trans (stackBL.trans ((congrArg (· - 288#64) same.stack).trans
        (stackBR.symm.trans (view_sp _ _).symm))))
  rw [← cEq] at pathCR ownCR
  let c := dispatchL
  have pathABCL := pathABL.append pathCL
  have ownABCL := ownAppend ownABL ownCL
  have sharedABCL := pathABCL.sameShared callL.layout ownABCL
  have literalL (i : Fin 128) : middleL.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec := by
    have here := caller_region_contains_offset (basePointRegion base) callL.code.literal.1 i.val i.isLt
    exact (readShared sharedABCL (.inr (.inr (.inl here)))).trans (callL.code.literal.2 i)
  have pointValidL : PointEncode.WellFormed (PointAdd.ARM64.pointAt middleL (PointMul.ARM64.inputPoint middleL).base) := by
    rw [mulUsesBasePoint mulArgsL literalL]
    exact basePointBytes_formed
  let mulL := mulInvocation callL.layout mulArgsL stackBL (callL.code.multiply middleL sharedABCL) pointValidL
    (fun p held => (pathABCL.keepsGrants p held).1) (pathABCL.localLazy callL.layout)
  have startMulL : mulL.cpu = middleL := by unfold mulL mulInvocation; rfl
  have pathABCR := pathABR.append pathCR
  have ownABCR := ownAppend ownABR ownCR
  have sharedABCR := pathABCR.sameShared callR.layout ownABCR
  have literalR (i : Fin 128) : middleR.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec := by
    have here := caller_region_contains_offset (basePointRegion base) callR.code.literal.1 i.val i.isLt
    exact (readShared sharedABCR (.inr (.inr (.inl here)))).trans (callR.code.literal.2 i)
  have pointValidR : PointEncode.WellFormed (PointAdd.ARM64.pointAt middleR (PointMul.ARM64.inputPoint middleR).base) := by
    rw [mulUsesBasePoint mulArgsR literalR]
    exact basePointBytes_formed
  let mulR := mulInvocation callR.layout mulArgsR stackBR (callR.code.multiply middleR sharedABCR) pointValidR
    (fun p held => (pathABCR.keepsGrants p held).1) (pathABCR.localLazy callR.layout)
  have startMulR : mulR.cpu = middleR := by unfold mulR mulInvocation; rfl

  let beginMul := 0 + ((a ++ b) ++ c).length
  let mulInsideL := mulScope callL.layout mulArgsL stackBL mulL startMulL
  let mulInsideR := mulScope callR.layout mulArgsR stackBR mulR startMulR
  have stackMatch : sL.sp - 288#64 = sR.sp - 288#64 := congrArg (· - 288#64) same.stack
  have mulStack : middleL.sp = middleR.sp :=
    mulArgsL.stack.trans (stackBL.trans (stackMatch.trans (stackBR.symm.trans mulArgsR.stack.symm)))
  have mulPublic : PointMul.ARM64.SamePublic mulL mulR := by
    constructor <;> rw [startMulL, startMulR]
    · exact mulStack
    · rw [mulArgsL.scalar, mulArgsR.scalar, stackBL, stackBR, stackMatch]
    · rw [mulArgsL.point, mulArgsR.point]
    · rw [mulArgsL.result, mulArgsR.result, stackBL, stackBR, stackMatch]
    · rw [mulArgsL.link, mulArgsR.link]
  obtain ⟨multipliedL, multipliedR, d, _, nativeDL, nativeDR, valueDL, valueDR, childDL, childDR⟩ :=
    multiplyPaired mulPublic (mulInsideL.environment envL beginMul) (mulInsideR.environment envR beginMul)
  have ownDL := fun ev seen => mulInsideL.access (childDL ev seen)
  have ownDR := fun ev seen => mulInsideR.access (childDR ev seen)
  have pathDL : Scheduled envL beginMul middleL d multipliedL := by
    simpa only [Nat.add_zero, startMulL] using
      Scheduled.ofMul (mulScope callL.layout mulArgsL stackBL mulL startMulL) envL beginMul nativeDL
  have pathABCDL := pathABCL.append pathDL
  have ownABCDL := ownAppend ownABCL ownDL
  have sharedABCDL := pathABCDL.sameShared callL.layout ownABCDL
  have mulSPL : multipliedL.sp = middleL.sp := valueDL.abi.stack.trans (congrArg State.sp startMulL)
  have stackDL : multipliedL.sp = sL.sp - 288#64 := mulSPL.trans (mulArgsL.stack.trans stackBL)
  have returnDL : multipliedL.pc = base + 64#64 :=
    valueDL.returns.pc.trans ((congrArg (fun st : State => st.readReg64 .lr) startMulL).trans mulArgsL.link)
  have destinationDL : multipliedL.readReg64 .x19 = sL.readReg64 .x1 :=
    (valueDL.returns.saved ⟨2, by decide⟩).trans
      ((congrArg (fun st : State => st.readReg64 .x19) startMulL).trans
        (mulArgsL.savedOutput.trans destinationBL))
  have pathDR : Scheduled envR beginMul middleR d multipliedR := by
    simpa only [Nat.add_zero, startMulR] using
      Scheduled.ofMul (mulScope callR.layout mulArgsR stackBR mulR startMulR) envR beginMul nativeDR
  have pathABCDR := pathABCR.append pathDR
  have ownABCDR := ownAppend ownABCR ownDR
  have sharedABCDR := pathABCDR.sameShared callR.layout ownABCDR
  have mulSPR : multipliedR.sp = middleR.sp := valueDR.abi.stack.trans (congrArg State.sp startMulR)
  have stackDR : multipliedR.sp = sR.sp - 288#64 := mulSPR.trans (mulArgsR.stack.trans stackBR)
  have returnDR : multipliedR.pc = base + 64#64 :=
    valueDR.returns.pc.trans ((congrArg (fun st : State => st.readReg64 .lr) startMulR).trans mulArgsR.link)
  have destinationDR : multipliedR.readReg64 .x19 = sR.readReg64 .x1 :=
    (valueDR.returns.saved ⟨2, by decide⟩).trans
      ((congrArg (fun st : State => st.readReg64 .x19) startMulR).trans
        (mulArgsR.savedOutput.trans destinationBR))
  obtain ⟨enteredL, encodeDispatchL, pathEL, encodeArgsL, lenEL, holdEL, ownEL, encodeShapeL⟩ :=
    scheduledEncodeDispatch ⟨returnDL, valueDL.returns.live, callL.code.wrapper multipliedL sharedABCDL⟩ envL
      (0 + (((a ++ b) ++ c) ++ d).length)
  obtain ⟨enteredR, encodeDispatchR, pathER, encodeArgsR, lenER, holdER, ownER, encodeShapeR⟩ :=
    scheduledEncodeDispatch ⟨returnDR, valueDR.returns.live, callR.code.wrapper multipliedR sharedABCDR⟩ envR
      (0 + (((a ++ b) ++ c) ++ d).length)

  have eEq : encodeDispatchL = encodeDispatchR := by
    rw [encodeShapeL, encodeShapeR]
    exact encodeEvents_public (returnDL.trans returnDR.symm)
      ((view_sp _ _).trans (stackDL.trans (stackMatch.trans (stackDR.symm.trans (view_sp _ _).symm))))
  rw [← eEq] at pathER ownER
  let e := encodeDispatchL
  have pathABCDEL := pathABCDL.append pathEL
  have ownABCDEL := ownAppend ownABCDL ownEL
  have sharedABCDEL := pathABCDEL.sameShared callL.layout ownABCDEL
  have pointKeptL (i : Fin 128) : enteredL.mem.read8 (multipliedL.sp + 64#64 + BitVec.ofNat 64 i.val) =
      multipliedL.mem.read8 (multipliedL.sp + 64#64 + BitVec.ofNat 64 i.val) := by
    obtain ⟨_, slot, _⟩ := encodeRegions encodeArgsL stackDL destinationDL
    have fit : (pointSlot sL).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _
      callL.layout.frameValid (by change _ ≤ 1504; decide)
    have within := caller_region_contains_offset (pointSlot sL) fit i.val i.isLt
    rw [← slot] at within
    change (PointEncode.ARM64.inputRegion enteredL).Contains (enteredL.readReg64 .x0 + BitVec.ofNat 64 i.val) at within
    rw [encodeArgsL.point, slot] at within
    apply read8_of_cell
    exact holdEL _ (.inr (.inl (sliceInside callL.layout (by decide : 1280 + 128 ≤ 1504) _ within)))
  have pointFromMulL := mulFeedsEncode mulArgsL mulSPL encodeArgsL pointKeptL
  have encodeValidL : PointEncode.WellFormed (PointEncode.ARM64.pointAt enteredL) := by
    rw [pointFromMulL, ← startMulL]
    exact valueDL.value.choose
  let encodeL := encodeInvocation callL.layout encodeArgsL stackDL destinationDL
    (callL.code.encode enteredL sharedABCDEL) encodeValidL
    (fun p held => (pathABCDEL.keepsGrants p held).1) (pathABCDEL.localLazy callL.layout)
  have startEncodeL : encodeL.cpu = enteredL := by unfold encodeL encodeInvocation; rfl
  have pathABCDER := pathABCDR.append pathER
  have ownABCDER := ownAppend ownABCDR ownER
  have sharedABCDER := pathABCDER.sameShared callR.layout ownABCDER
  have pointKeptR (i : Fin 128) : enteredR.mem.read8 (multipliedR.sp + 64#64 + BitVec.ofNat 64 i.val) =
      multipliedR.mem.read8 (multipliedR.sp + 64#64 + BitVec.ofNat 64 i.val) := by
    obtain ⟨_, slot, _⟩ := encodeRegions encodeArgsR stackDR destinationDR
    have fit : (pointSlot sR).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _
      callR.layout.frameValid (by change _ ≤ 1504; decide)
    have within := caller_region_contains_offset (pointSlot sR) fit i.val i.isLt
    rw [← slot] at within
    change (PointEncode.ARM64.inputRegion enteredR).Contains (enteredR.readReg64 .x0 + BitVec.ofNat 64 i.val) at within
    rw [encodeArgsR.point, slot] at within
    apply read8_of_cell
    exact holdER _ (.inr (.inl (sliceInside callR.layout (by decide : 1280 + 128 ≤ 1504) _ within)))
  have pointFromMulR := mulFeedsEncode mulArgsR mulSPR encodeArgsR pointKeptR
  have encodeValidR : PointEncode.WellFormed (PointEncode.ARM64.pointAt enteredR) := by
    rw [pointFromMulR, ← startMulR]
    exact valueDR.value.choose
  let encodeR := encodeInvocation callR.layout encodeArgsR stackDR destinationDR
    (callR.code.encode enteredR sharedABCDER) encodeValidR
    (fun p held => (pathABCDER.keepsGrants p held).1) (pathABCDER.localLazy callR.layout)
  have startEncodeR : encodeR.cpu = enteredR := by unfold encodeR encodeInvocation; rfl

  let beginEncode := 0 + ((((a ++ b) ++ c) ++ d) ++ e).length
  let encodeInsideL := encodeScope callL.layout encodeArgsL stackDL destinationDL encodeL startEncodeL
  let encodeInsideR := encodeScope callR.layout encodeArgsR stackDR destinationDR encodeR startEncodeR
  have encodePublic : PointEncode.ARM64.SamePublic encodeL encodeR := by
    constructor <;> rw [startEncodeL, startEncodeR]
    · rw [encodeArgsL.stack, encodeArgsR.stack, stackDL, stackDR, stackMatch]
    · change enteredL.readReg64 .x0 = enteredR.readReg64 .x0
      rw [encodeArgsL.point, encodeArgsR.point, stackDL, stackDR, stackMatch]
    · change enteredL.readReg64 .x1 = enteredR.readReg64 .x1
      rw [encodeArgsL.result, encodeArgsR.result, destinationDL, destinationDR, same.destination]
    · rw [encodeArgsL.link, encodeArgsR.link]
  obtain ⟨encodedL, encodedR, f, nativeFL, nativeFR, valueFL, valueFR, childFL, childFR⟩ :=
    encodePaired encodePublic (encodeInsideL.environment envL beginEncode)
      (encodeInsideR.environment envR beginEncode)
  have ownFL := fun ev seen => encodeInsideL.access (childFL ev seen)
  have ownFR := fun ev seen => encodeInsideR.access (childFR ev seen)
  have pathFL : Scheduled envL beginEncode enteredL f encodedL := by
    simpa only [Nat.add_zero, startEncodeL] using
      Scheduled.ofEncode (encodeScope callL.layout encodeArgsL stackDL destinationDL encodeL startEncodeL) envL beginEncode nativeFL
  have pathABCDEFL := pathABCDEL.append pathFL
  have ownABCDEFL := ownAppend ownABCDEL ownFL
  have sharedABCDEFL := pathABCDEFL.sameShared callL.layout ownABCDEFL
  have stackFL : encodedL.sp = sL.sp - 288#64 :=
    valueFL.stack.trans ((congrArg State.sp startEncodeL).trans (encodeArgsL.stack.trans stackDL))
  have returnFL : encodedL.pc = base + 76#64 :=
    valueFL.pc.trans ((congrArg (fun st : State => st.readReg64 .lr) startEncodeL).trans encodeArgsL.link)
  have savedFL (i : Fin 12) : encodedL.mem.read64 (sL.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      sL.readReg64 (savedRegister i.val) := by
    rw [← savedL i]
    apply read64_eq_of_cells
    intro j
    let p := sL.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have held : (scope profile base sL).protected p := .inr (.inl (savedInside callL.layout i j))
    have fUntouched : encodedL.mem.cells p = enteredL.mem.cells p := by
      apply pathFL.keepsCells p held
      exact fun ev seen written => savedNoWritesEncode callL.layout encodeArgsL stackDL destinationDL i j
        (startEncodeL ▸ (childFL ev seen |>.2.1 p written))
    have dUntouched : multipliedL.mem.cells p = middleL.mem.cells p := by
      apply pathDL.keepsCells p held
      exact fun ev seen written => savedNoWritesMul callL.layout mulArgsL stackBL i j
        (startMulL ▸ (childDL ev seen |>.2.1 p written))
    have bUntouched : expandedL.mem.cells p = openedL.mem.cells p := by
      apply pathBL.keepsCells p held
      exact fun ev seen written => savedNoWritesExpand callL.layout expandArgsL i j
        (startExpandL ▸ (childBL ev seen |>.2.1 p written))
    exact fUntouched.trans ((holdEL p held).trans (dUntouched.trans ((holdCL p held).trans bUntouched)))
  have pathFR : Scheduled envR beginEncode enteredR f encodedR := by
    simpa only [Nat.add_zero, startEncodeR] using
      Scheduled.ofEncode (encodeScope callR.layout encodeArgsR stackDR destinationDR encodeR startEncodeR) envR beginEncode nativeFR
  have pathABCDEFR := pathABCDER.append pathFR
  have ownABCDEFR := ownAppend ownABCDER ownFR
  have sharedABCDEFR := pathABCDEFR.sameShared callR.layout ownABCDEFR
  have stackFR : encodedR.sp = sR.sp - 288#64 :=
    valueFR.stack.trans ((congrArg State.sp startEncodeR).trans (encodeArgsR.stack.trans stackDR))
  have returnFR : encodedR.pc = base + 76#64 :=
    valueFR.pc.trans ((congrArg (fun st : State => st.readReg64 .lr) startEncodeR).trans encodeArgsR.link)
  have savedFR (i : Fin 12) : encodedR.mem.read64 (sR.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      sR.readReg64 (savedRegister i.val) := by
    rw [← savedR i]
    apply read64_eq_of_cells
    intro j
    let p := sR.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have held : (scope profile base sR).protected p := .inr (.inl (savedInside callR.layout i j))
    have fUntouched : encodedR.mem.cells p = enteredR.mem.cells p := by
      apply pathFR.keepsCells p held
      exact fun ev seen written => savedNoWritesEncode callR.layout encodeArgsR stackDR destinationDR i j
        (startEncodeR ▸ (childFR ev seen |>.2.1 p written))
    have dUntouched : multipliedR.mem.cells p = middleR.mem.cells p := by
      apply pathDR.keepsCells p held
      exact fun ev seen written => savedNoWritesMul callR.layout mulArgsR stackBR i j
        (startMulR ▸ (childDR ev seen |>.2.1 p written))
    have bUntouched : expandedR.mem.cells p = openedR.mem.cells p := by
      apply pathBR.keepsCells p held
      exact fun ev seen written => savedNoWritesExpand callR.layout expandArgsR i j
        (startExpandR ▸ (childBR ev seen |>.2.1 p written))
    exact fUntouched.trans ((holdER p held).trans (dUntouched.trans ((holdCR p held).trans bUntouched)))
  obtain ⟨outL, retL, pathGL, abiL, lenGL, holdGL, ownGL, retShapeL⟩ :=
    scheduledReturn callL.layout callL.live ⟨returnFL, valueFL.live, callL.code.wrapper encodedL sharedABCDEFL⟩
      envL (0 + (((((a ++ b) ++ c) ++ d) ++ e) ++ f).length)
      (preparedReturn callL.layout pathABCDEFL stackFL savedFL)
  obtain ⟨outR, retR, pathGR, abiR, lenGR, holdGR, ownGR, retShapeR⟩ :=
    scheduledReturn callR.layout callR.live ⟨returnFR, valueFR.live, callR.code.wrapper encodedR sharedABCDEFR⟩
      envR (0 + (((((a ++ b) ++ c) ++ d) ++ e) ++ f).length)
      (preparedReturn callR.layout pathABCDEFR stackFR savedFR)

  have gEq : retL = retR := by
    rw [retShapeL, retShapeR, returnFL, returnFR, stackFL, stackFR, stackMatch, same.link]
  rw [← gEq] at pathGR
  exact ⟨outL, outR, _, pathABCDEFL.append pathGL, pathABCDEFR.append pathGR⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
