import Proofs.Ed25519PointDecode.RISCV64PrefixState

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Base.ByteOrder (ofLE)

structure PrefixContext (base : Addr) (root : BorrowScope) (s : CPU) : Prop where
  placement : PrefixFieldPlacement base s
  rights : ScopedPermissions root s.mem
  rootRAM : ∀ p, root.protected p → RAMWindow p 1
  wrapper : CallerText linkedText base 590 s
  addition : CallerText Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add) 170 s
  subtraction : CallerText Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub) 200 s
  freeze : CallerText Crypto.Ed25519.Freeze.riscvInstructions (childBase base .freeze) 186 s
  multiplication : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670 s
  power : CallerText Crypto.Ed25519.FePow.RISCV64.instructions (childBase base .pow) 196 s
  separateAdd : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .add, 170⟩
  separateSub : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .sub, 200⟩
  separateFreeze : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .freeze, 186⟩
  mulScratch : MultiplyScratch base s
  powScratch : PowerScratch base s
  sourceRAM : ∀ arg, SourceSlot arg → RAMWindow (arg.address base s) 32
  localRAM : ∀ arg, LocalSlot arg → RAMWindow (arg.address base s) 32
  powInside : ∀ p, ((⟨childBase base .pow, 196⟩ : Region).Contains p ∨
    (⟨childBase base .mul, 670⟩ : Region).Contains p ∨
    (⟨s.reg 2#5, 352⟩ : Region).Contains p ∨
    (⟨base + BitVec.ofNat 64 exponentOffset, 32⟩ : Region).Contains p ∨
    (powerScratch s).Contains p) → root.protected p

theorem stagePC_even {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (a : base.toNat % 8 = 0) (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    s.pc.toNat % 2 = 0 := by
  have checked : ∀ j : Fin candidateStages.size,
    (BitVec.ofNat 64 (stageAt j).startPC).toNat % 2 = 0 := by decide +kernel
  have h := checked i
  rw [pc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

theorem childText {image : List (Array UInt8)} {base : Addr} {length : Nat} {s : CPU}
    {i : Fin candidateStages.size} (args : PrefixArguments base s i)
    {address : Addr} (text : CallerText image address length s) :
    CallerText image address length (childEntry s i) := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j h
    change UInt8.ofBitVec ((childEntry s i).mem.read8 (address + BitVec.ofNat 64 j)) = _
    rw [args.memory]
    exact text.loaded j h
  · rw [args.memory]
    exact text.exec

set_option maxRecDepth 16000 in
theorem prefixPowerExponent :
    ∀ i : Fin candidateStages.size, i.val < 18 → (stageAt i).call = .pow →
      (stageAt i).arg 11#5 = .literal exponentOffset := by decide +kernel

set_option maxRecDepth 16000 in
theorem PrefixContext.stage {base : Addr} {root : BorrowScope} {s : CPU}
    {i : Fin candidateStages.size} {fields : Fields PointEncode.Encoding}
    (ctx : PrefixContext base root s) (store : FieldStore base s fields) (localStage : LocalStage i)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    ∃ out events, FieldStageRun base root i s out events := by
  have even := stagePC_even ctx.placement.baseAligned pc
  let args := prefixArguments i localStage ctx.placement pc
  cases isOp : (stageAt i).call with
  | add =>
    exact runAddPrefix isOp args pc even ctx.wrapper ctx.rights ctx.rootRAM
      (childText args ctx.addition) ctx.separateAdd
  | sub =>
    exact runSubtractPrefix isOp args pc even ctx.wrapper ctx.rights ctx.rootRAM
      (childText args ctx.subtraction) ctx.separateSub
  | freeze =>
    exact runFreezePrefix isOp args pc even ctx.wrapper ctx.rights ctx.rootRAM
      (childText args ctx.freeze) ctx.separateFreeze
  | mul =>
    exact runMultiplyPrefix localStage isOp args pc even ctx.wrapper ctx.rights ctx.rootRAM
      (childText args ctx.multiplication) ctx.powScratch.keepsMultiplier ctx.mulScratch ctx.powScratch.extent
  | pow =>
    have early := power_is_prefix i isOp
    have binary : (stageAt i).call ≠ .freeze := by rw [isOp]; decide
    obtain ⟨dstSlot, leftSlot, rightSlot⟩ := prefix_slots i early
    obtain ⟨left, right, _⟩ := stage_input_binding base s i pc
    have atOut := stage_destination pc
    have out : (childEntry s i).reg 12#5 = (stageAt i).writeSlot.address base s := by
      simpa only [destination, binary] using atOut
    change (childEntry s i).reg 10#5 = _ at left
    change (childEntry s i).reg 11#5 = _ at right
    have inputRAM := left.symm ▸ ctx.sourceRAM _ leftSlot
    have exponentRAM := right.symm ▸ ctx.sourceRAM _ (rightSlot binary)
    have outputRAM := out.symm ▸ ctx.localRAM _ dstSlot
    have exponentFits : ofLE (fieldAt (childEntry s i) ((childEntry s i).reg 11#5)) < 2^255 := by
      rw [fieldAt_memory args.memory, right, prefixPowerExponent i early isOp]
      change ofLE (fieldAt s (base + BitVec.ofNat 64 exponentOffset)) < 2^255
      rw [store.literals exponentOffset (by decide)]
      change ofLE exponentBytes < 2^255
      rw [exponentBytes, ofLE_bytes exponent (by decide +kernel)]
      decide +kernel
    have powerInside (p : Addr)
        (hit : (Crypto.Ed25519.FePow.RISCV64.scope (childBase base .pow) (childEntry s i)).protected p) :
        root.protected p := by
      apply ctx.powInside
      change ( ((⟨childBase base .pow, 196⟩ : Region).Contains p ∨
        (⟨childBase base .pow + 400#64, 670⟩ : Region).Contains p ∨
        (⟨(childEntry s i).reg 10#5, 32⟩ : Region).Contains p ∨
        (⟨(childEntry s i).reg 11#5, 32⟩ : Region).Contains p) ∨
        (⟨(childEntry s i).reg 2#5 - 272#64, 272⟩ : Region).Contains p ∨
        (⟨(childEntry s i).reg 12#5, 32⟩ : Region).Contains p) at hit
      rw [show childBase base .pow + 400#64 = childBase base .mul by
        simp [childBase, FieldOperation.offset, powOffset, mulOffset, BitVec.add_assoc],
        left, right, out, args.sp, prefixPowerExponent i early isOp] at hit
      rcases hit with (powerText | mulText | lhs | rhs) | scratch | dst
      · exact .inl powerText
      · exact .inr (.inl mulText)
      · have powerArg : ∀ j : Fin candidateStages.size, j.val < 18 → (stageAt j).call = .pow →
              (stageAt j).arg 10#5 = .stack 192 := by decide +kernel
        rw [powerArg i early isOp] at lhs
        exact .inr (.inr (.inl (localField_inside s ctx.placement.stack 192 (by decide) p lhs)))
      · exact .inr (.inr (.inr (.inl rhs)))
      · exact .inr (.inr (.inr (.inr scratch)))
      · exact .inr (.inr (.inl ((ctx.placement.localSlots dstSlot).2.2 p dst).1))
    exact runPowerPrefix early isOp args pc even ctx.wrapper ctx.rights
      (childText args ctx.power) (childText args ctx.multiplication) ctx.powScratch
      inputRAM exponentRAM outputRAM exponentFits powerInside


open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

set_option maxRecDepth 16000 in
theorem PrefixContext.follow {base : Addr} {root : BorrowScope} {s out : CPU} {events : List (List Access)}
    (ctx : PrefixContext base root s) (path : BorrowedSailTrace root.protected s events out)
    (sp : out.reg 2#5 = s.reg 2#5) : PrefixContext base root out := by
  have mulOffset : multiplyScratch out = multiplyScratch s := by simp only [multiplyScratch, sp]
  have powOffset : powerScratch out = powerScratch s := by simp only [powerScratch, sp]
  have read (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) :
      out.mem.canRead p n = true := path.keepsRead p n allowed
  have write (p : Addr) (n : Nat) : out.mem.canWrite p n = s.mem.canWrite p n :=
    allPerm_eq_of_perm path.permissions _ p n
  have source (arg : Argument) (fit : SourceSlot arg) : arg.address base out = arg.address base s := by
    cases arg with
    | stack n => simp only [Argument.address, sp]
    | literal n => rfl
    | regOffset r n => exact False.elim fit
  have place : PrefixFieldPlacement base out := {
    stack := by rw [sp]; exact ctx.placement.stack
    stackAligned := sp.symm ▸ ctx.placement.stackAligned
    stackReadable := fun p h => read p 1 (ctx.placement.stackReadable p (sp ▸ h))
    stackWritable := fun p h => (write p 1).trans (ctx.placement.stackWritable p (sp ▸ h))
    baseAligned := ctx.placement.baseAligned
    literalFits := ctx.placement.literalFits
    literalReadable := fun off fit p h => read p 1 (ctx.placement.literalReadable off fit p h)
    stackLiteral := fun off fit => by rw [sp]; exact ctx.placement.stackLiteral off fit }
  have multiply : MultiplyScratch base out := {
    valid := mulOffset.symm ▸ ctx.mulScratch.valid
    left := fun arg fit => by rw [mulOffset, source arg fit]; exact ctx.mulScratch.left arg fit
    out := by rw [mulOffset, sp]; exact ctx.mulScratch.out
    code := mulOffset.symm ▸ ctx.mulScratch.code
    read := fun p hit => read p 1 (ctx.mulScratch.read p (mulOffset ▸ hit))
    write := fun p hit => (write p 1).trans (ctx.mulScratch.write p (mulOffset ▸ hit)) }
  have power : PowerScratch base out := {
    extent := sp.symm ▸ ctx.powScratch.extent
    area := by
      rw [powOffset]
      exact ⟨ctx.powScratch.area.ram, ctx.powScratch.area.aligned,
        fun j h => read _ _ (ctx.powScratch.area.read j h),
        fun j h => (write _ _).trans (ctx.powScratch.area.write j h)⟩
    inputs := fun arg fit => by rw [powOffset, source arg fit]; exact ctx.powScratch.inputs arg fit
    locals := by rw [powOffset, sp]; exact ctx.powScratch.locals
    code := powOffset.symm ▸ ctx.powScratch.code
    multiplier := powOffset.symm ▸ ctx.powScratch.multiplier
    keepsCode := sp.symm ▸ ctx.powScratch.keepsCode
    keepsMultiplier := sp.symm ▸ ctx.powScratch.keepsMultiplier }
  exact {
    placement := place
    rights := ctx.rights.preserved path.permissions
    rootRAM := ctx.rootRAM
    wrapper := ctx.wrapper.native path
    addition := ctx.addition.native path
    subtraction := ctx.subtraction.native path
    freeze := ctx.freeze.native path
    multiplication := ctx.multiplication.native path
    power := ctx.power.native path
    separateAdd := sp.symm ▸ ctx.separateAdd
    separateSub := sp.symm ▸ ctx.separateSub
    separateFreeze := sp.symm ▸ ctx.separateFreeze
    mulScratch := multiply
    powScratch := power
    sourceRAM := fun arg fit => (source arg fit).symm ▸ ctx.sourceRAM arg fit
    localRAM := fun arg fit => by
      cases arg with
      | stack off => rw [Argument.address, sp]; exact ctx.localRAM (.stack off) fit
      | literal | regOffset => exact False.elim fit
    powInside := fun p hit => ctx.powInside p (by simpa only [sp, powOffset] using hit) }


open PointEncode (Encoding)

inductive PrefixTrace (base : Addr) (start : CPU) :
    Nat → List (List Access) → Prop where
  | nil : PrefixTrace base start 0 []
  | next {n : Nat} {s : CPU} {front back : List (List Access)} (fit : n < 18)
      (prior : PrefixTrace base start n front)
      (stack : s.reg 2#5 = start.reg 2#5)
      (stage : StageTrace base ⟨n, Nat.lt_trans fit (by decide)⟩ s back)
      (exponent : let i : Fin candidateStages.size := ⟨n, Nat.lt_trans fit (by decide)⟩
        (stageAt i).call = .pow →
          fieldAt (childEntry s i) ((childEntry s i).reg 11#5) = exponentBytes) :
      PrefixTrace base start (n + 1) (front ++ back)

theorem PrefixTrace.paired {base : Addr} {s t : CPU} {n : Nat} {a b : List (List Access)}
    (left : PrefixTrace base s n a) (right : PrefixTrace base t n b)
    (stack : s.reg 2#5 = t.reg 2#5) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | next fit prior sp stage exponent ih =>
    cases right with
    | next otherFit otherPrior otherSP otherStage otherExponent =>
      rw [ih otherPrior, stage.paired otherStage (sp.trans (stack.trans otherSP.symm))
        (by intro impossible; simp only [Fin.val_mk] at impossible; omega)
        (by intro impossible; simp only [Fin.val_mk] at impossible; omega)
        (fun power => (exponent power).trans (otherExponent power).symm)]

structure PrefixRun (base : Addr) (root : BorrowScope) (start out : CPU)
    (initial : Fields Encoding) (n : Nat) (events : List (List Access)) : Prop where
  sail : BorrowedSailTrace root.protected start events out
  observed : PrefixTrace base start n events
  count : events.length ≤ n * fieldStageBound
  context : PrefixContext base root out
  state : PrefixState base out initial n
  sp : out.reg 2#5 = start.reg 2#5
  output : out.reg 8#5 = start.reg 8#5
  sign : out.reg 9#5 = start.reg 9#5
  keeps : ∀ p, ¬(⟨start.reg 2#5, 352⟩ : Region).Contains p →
    ¬(powerScratch start).Contains p → out.mem.cells p = start.mem.cells p

set_option maxRecDepth 16000 in
theorem runPrefix {base : Addr} {root : BorrowScope} {s : CPU} {initial : Fields Encoding}
    (context : PrefixContext base root s) (origin : PrefixState base s initial 0)
    (n : Nat) (bound : n ≤ 18) :
    ∃ out events, PrefixRun base root s out initial n events := by
  induction n with
  | zero => exact ⟨s, [], .nil _, .nil, by simp, context, origin, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨before, front, ran⟩ := ih (by omega)
    have fit : n < 18 := by omega
    let i : Fin candidateStages.size := ⟨n, Nat.lt_trans fit (by decide)⟩
    have entry : before.pc = base + BitVec.ofNat 64 (stageAt i).startPC := by
      have current := ran.state.pc
      rw [prefixPC, dif_pos fit] at current
      exact current
    obtain ⟨out, back, step⟩ := ran.context.stage ran.state.store (.inl (Nat.lt_trans fit (by decide : 18 < 19))) entry
    have exponent (power : (stageAt i).call = .pow) :
        fieldAt (childEntry before i) ((childEntry before i).reg 11#5) = exponentBytes := by
      have arg := prefixArguments i (.inl (Nat.lt_trans fit (by decide : 18 < 19))) ran.context.placement entry
      obtain ⟨_, right, _⟩ := stage_input_binding base before i entry
      change (childEntry before i).reg 11#5 = _ at right
      rw [fieldAt_memory arg.memory, right, prefixPowerExponent i fit power]
      exact ran.state.store.literals exponentOffset (by decide)
    refine ⟨out, front ++ back, ran.sail.append step.sail, .next fit ran.observed ran.sp step.observed exponent, ?_, ran.context.follow step.sail step.sp,
      ran.state.advance fit ran.context.placement ran.context.powScratch step,
      step.sp.trans ran.sp, step.output.trans ran.output, step.sign.trans ran.sign, ?_⟩
    · simp only [List.length_append, Nat.succ_mul]
      exact Nat.add_le_add ran.count step.count
    intro p localArea nestedArea
    have localFrame : ¬(⟨before.reg 2#5, 352⟩ : Region).Contains p := by
      simpa only [ran.sp] using localArea
    have nestedFrame : ¬(powerScratch before).Contains p := by
      simpa only [powerScratch, ran.sp] using nestedArea
    have destinationFrame : ¬(Crypto.X25519.Add.fieldRegion
        (destination (childEntry before i) (stageAt i).call)).Contains p := by
      intro hit
      rw [stage_destination entry] at hit
      exact localFrame ((ran.context.placement.localSlots (prefix_slots i fit).1).2.2 p hit).1
    exact (step.keeps p destinationFrame nestedFrame).trans (ran.keeps p localArea nestedArea)


structure CandidateValues (out : CPU) (ordinate : Encoding) : Prop where
  y : fieldAt out (localField out 0).base = ordinate
  zero : fieldAt out (localField out 288).base = PointDecode.zero
  one : fieldAt out (localField out 320).base = PointDecode.one
  root : fieldAt out (localField out 32).base = (candidateCalls ordinate).root
  v : fieldAt out (localField out 64).base = (candidateCalls ordinate).v
  u : fieldAt out (localField out 96).base = (candidateCalls ordinate).u
  test : fieldAt out (localField out 224).base = freeze (mul
    (mul (candidateCalls ordinate).root (candidateCalls ordinate).root) (candidateCalls ordinate).v)
  positive : fieldAt out (localField out 128).base = freeze (candidateCalls ordinate).u
  negative : fieldAt out (localField out 192).base = freeze (sub PointDecode.zero (freeze (candidateCalls ordinate).u))

set_option maxRecDepth 16000 in
theorem PrefixState.candidate {base : Addr} {out : CPU} {initial : Fields Encoding}
    (state : PrefixState base out initial 18)
    (zeroIn : initial 288 = PointDecode.zero) (oneIn : initial 320 = PointDecode.one) :
    CandidateValues out (initial 0) := by
  have exactFields := candidateFields_fromSlots fieldOperations initial
  dsimp only at exactFields
  have y2 := exactFields
  change prefixFields initial 18 0 = _ ∧ _ at y2
  rw [zeroIn, oneIn] at y2
  obtain ⟨y, z, o, root, v, u, test, positive, negative⟩ := y2
  exact ⟨(state.store.locals 0 (by decide)).trans y,
    (state.store.locals 288 (by decide)).trans z, (state.store.locals 320 (by decide)).trans o,
    (state.store.locals 32 (by decide)).trans root, (state.store.locals 64 (by decide)).trans v,
    (state.store.locals 96 (by decide)).trans u, (state.store.locals 224 (by decide)).trans test,
    (state.store.locals 128 (by decide)).trans positive, (state.store.locals 192 (by decide)).trans negative⟩

end Crypto.Ed25519.PointDecode.RISCV64
