import Proofs.Ed25519PublicKey.ARM64QualifiedValue
import Proofs.Ed25519PublicKey.ARM64QualifiedReturn

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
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
  obtain ⟨opened, a, pathA, expandArgs, lenA, sharedA, saved, ownA⟩ :=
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
  obtain ⟨middle, c, pathC, mulArgs, lenC, holdC, ownC⟩ :=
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
  obtain ⟨entered, e, pathE, encodeArgs, lenE, holdE, ownE⟩ :=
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
  obtain ⟨out, g, pathG, abi, lenG, holdG, ownG⟩ :=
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

end Crypto.Ed25519.PublicKey.ARM64.Qualified
