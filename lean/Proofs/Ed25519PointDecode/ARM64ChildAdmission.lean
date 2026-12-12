import Proofs.Ed25519PointDecode.ARM64FieldPlacement

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (alignedOffset)

def childBase (base : BitVec 64) (op : FieldOperation) : BitVec 64 :=
  base + BitVec.ofNat 64 op.offset

private theorem childStackAligned {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (g : PrefixPlacement base s) (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    (enterField i s).spAligned = true := by
  rw [State.spAligned, enterField, (fieldStage_arguments_effect i base s pc).stack]
  apply beq_iff_eq.mpr
  have low : s.sp.setWidth 4 = 0#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact g.stackAligned
  have masked (x : BitVec 64) : x &&& 15#64 = (x.setWidth 4).zeroExtend 64 := by bv_kernel
  rw [masked, low]
  rfl


set_option maxRecDepth 16000 in
private theorem linkMultiple :
    ∀ i : Fin fieldStages.size, (BitVec.ofNat 64 ((stageAt i).callPC + 4)).toNat % 4 = 0 := by
  decide +kernel

private theorem childReturnAligned {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (g : PrefixPlacement base s) (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    ((enterField i s).readReg64 .lr).toNat % 4 = 0 := by
  rw [enterField, (fieldStage_arguments_effect i base s pc).link, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
  have off := linkMultiple i
  have b := g.baseAligned
  omega

structure ChildText (image : Program) (area : Region) (s : State) : Prop where
  code : image.CodeLoaded s.mem
  fits : area.Valid
  outsideStack : (localSlots s).Disjoint area

private theorem childLanding {base : BitVec 64} {s : State} {i : Fin fieldStages.size} {op : FieldOperation}
    (kind : (stageAt i).operation = op)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) : (enterField i s).pc = childBase base op := by
  rw [enterField, (fieldStage_arguments_effect i base s pc).pc, kind]
  rfl

def addPrefixInvocation {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (kind : (stageAt i).operation = .add) (active : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (g : PrefixPlacement base s) (stage : LocalStage i)
    (text : ChildText (Crypto.Ed25519.Add.ARM64.image (childBase base .add))
      (Crypto.Ed25519.Add.ARM64.Standard.imageRegion (childBase base .add)) s) :
    Crypto.Ed25519.Add.ARM64.Standard.Invocation (childBase base .add) := by
  let u := enterField i s
  have notFreeze : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  have arguments := binaryPrefixArguments g stage notFreeze pc
  have operands := arguments.1
  have dst := arguments.2
  have entered := fieldStage_arguments_effect i base s pc
  exact {
    cpu := u
    pc := childLanding kind pc
    live := entered.status.trans active
    code := entered.memory.symm ▸ text.code
    codeExtent := text.fits
    resultExtent := operands.resultFits
    leftExtent := operands.leftFits
    rightExtent := operands.rightFits
    leftDisjoint := operands.separateLeft
    rightDisjoint := operands.separateRight
    codeDisjoint := fun p both => text.outsideStack p ⟨dst p both.1, both.2⟩
    alignedResult := operands.resultAligned
    alignedLeft := operands.leftAligned
    alignedRight := operands.rightAligned
    alignedStack := childStackAligned g pc
    alignedReturn := childReturnAligned g pc
    readLeft := operands.readLeft
    readRight := operands.readRight
    writeResult := operands.writeResult }

def subtractPrefixInvocation {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (kind : (stageAt i).operation = .sub) (active : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (g : PrefixPlacement base s) (stage : LocalStage i)
    (text : ChildText (Crypto.Ed25519.Sub.ARM64.image (childBase base .sub))
      (Crypto.Ed25519.Sub.ARM64.Standard.imageRegion (childBase base .sub)) s) :
    Crypto.Ed25519.Sub.ARM64.Standard.Invocation (childBase base .sub) := by
  let u := enterField i s
  have notFreeze : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  have arguments := binaryPrefixArguments g stage notFreeze pc
  have operands := arguments.1
  have dst := arguments.2
  have entered := fieldStage_arguments_effect i base s pc
  exact {
    cpu := u
    pc := childLanding kind pc
    live := entered.status.trans active
    code := entered.memory.symm ▸ text.code
    codeExtent := text.fits
    resultExtent := operands.resultFits
    leftExtent := operands.leftFits
    rightExtent := operands.rightFits
    leftDisjoint := operands.separateLeft
    rightDisjoint := operands.separateRight
    codeDisjoint := fun p both => text.outsideStack p ⟨dst p both.1, both.2⟩
    alignedResult := operands.resultAligned
    alignedLeft := operands.leftAligned
    alignedRight := operands.rightAligned
    alignedStack := childStackAligned g pc
    alignedReturn := childReturnAligned g pc
    readLeft := operands.readLeft
    readRight := operands.readRight
    writeResult := operands.writeResult }

def mulScratch (s : State) : Region := ⟨s.sp - 64#64, 64⟩

structure MultiplyPlacement (base : BitVec 64) (s : State) : Prop where
  extent : (mulScratch s).Valid
  beforeLocals : (mulScratch s).Disjoint (localSlots s)
  outsideLiteral : ∀ off, LiteralSlot off → (mulScratch s).Disjoint (literalField base off)
  outsideCode : (mulScratch s).Disjoint (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul))
  read : ∀ p, (mulScratch s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (mulScratch s).Contains p → s.mem.canWrite p 1 = true

theorem MultiplyPlacement.sourceSeparate {base : BitVec 64} {s : State}
    (m : MultiplyPlacement base s) (g : PrefixPlacement base s) {a : Argument} (src : PrefixSource a) :
    (mulScratch s).Disjoint (fieldRegion (a.address base s)) := by
  rcases prefixSource_shape src with localArg | ⟨off, rfl, literal⟩
  · intro p both
    exact m.beforeLocals p ⟨both.1, ((g.localArgument localArg).2.2 p both.2).1⟩
  · exact m.outsideLiteral off literal

def multiplyPrefixInvocation {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (kind : (stageAt i).operation = .mul) (active : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (g : PrefixPlacement base s) (stage : LocalStage i) (scratch : MultiplyPlacement base s)
    (text : ChildText (Crypto.Ed25519.FeMul.ARM64.image (childBase base .mul))
      (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul)) s) :
    Crypto.Ed25519.FeMul.ARM64.Standard.Invocation (childBase base .mul) := by
  let u := enterField i s
  have notFreeze : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  have arguments := binaryPrefixArguments g stage notFreeze pc
  have operands := arguments.1
  have dst := arguments.2
  have entered := fieldStage_arguments_effect i base s pc
  have slots := localStageSlots i stage
  have left := slots.2.1
  have other := slots.2.2.2
  have regs := stageArgument_bindings i base s pc
  have l := regs.1
  have r := regs.2.1
  have leftEq : leftRegion u = fieldRegion (((stageAt i).argument .x0).address base s) := congrArg fieldRegion l
  have rightEq : rightRegion u = fieldRegion (((stageAt i).argument .x1).address base s) := congrArg fieldRegion r
  have scratchEq : Crypto.Ed25519.FeMul.ARM64.scratchRegion u = mulScratch s := by
    change (⟨u.sp - 64#64, 64⟩ : Region) = _
    rw [show u.sp = s.sp from entered.stack]
    rfl
  exact {
    cpu := u
    pc := childLanding kind pc
    live := entered.status.trans active
    code := entered.memory.symm ▸ text.code
    codeExtent := text.fits
    resultExtent := operands.resultFits
    leftExtent := operands.leftFits
    rightExtent := operands.rightFits
    separateLeft := operands.separateLeft
    separateRight := operands.separateRight
    codeDisjoint := fun p both => text.outsideStack p ⟨dst p both.1, both.2⟩
    alignedResult := operands.resultAligned
    alignedLeft := operands.leftAligned
    alignedRight := operands.rightAligned
    alignedStack := childStackAligned g pc
    alignedReturn := childReturnAligned g pc
    readLeft := operands.readLeft
    readRight := operands.readRight
    writeResult := operands.writeResult
    stackExtent := scratchEq.symm ▸ scratch.extent
    stackLeftDisjoint := by change (Crypto.Ed25519.FeMul.ARM64.scratchRegion u).Disjoint (leftRegion u); rw [scratchEq, leftEq]; exact scratch.sourceSeparate g left
    stackRightDisjoint := by change (Crypto.Ed25519.FeMul.ARM64.scratchRegion u).Disjoint (rightRegion u); rw [scratchEq, rightEq]; exact scratch.sourceSeparate g (other notFreeze).1
    stackResultDisjoint := fun p hit => scratch.beforeLocals p ⟨scratchEq ▸ hit.1, dst p hit.2⟩
    stackCodeDisjoint := scratchEq.symm ▸ scratch.outsideCode
    readStack := fun p hit => entered.memory.symm ▸ scratch.read p (scratchEq ▸ hit)
    writeStack := fun p hit => entered.memory.symm ▸ scratch.write p (scratchEq ▸ hit) }

def freezePrefixInvocation {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (kind : (stageAt i).operation = .freeze) (active : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (g : PrefixPlacement base s) (stage : LocalStage i)
    (text : ChildText (Crypto.Ed25519.Freeze.ARM64.image (childBase base .freeze))
      (Crypto.Ed25519.Freeze.ARM64.Standard.imageRegion (childBase base .freeze)) s) :
    Crypto.Ed25519.Freeze.ARM64.Standard.Invocation (childBase base .freeze) := by
  let u := enterField i s
  have slots := localStageSlots i stage
  have dst := slots.1
  have left := slots.2.1
  have distinct := slots.2.2.1
  have regs := stageArgument_bindings i base s pc
  have l := regs.1
  have r := regs.2.1
  have entered := fieldStage_arguments_effect i base s pc
  have dest : u.readReg64 .x1 = ((stageAt i).destination).address base s := by
    simpa only [FieldStage.destination, if_pos kind] using r
  have sourceEq : leftRegion u = fieldRegion (((stageAt i).argument .x0).address base s) :=
    congrArg fieldRegion l
  have outputEq : rightRegion u = fieldRegion (((stageAt i).destination).address base s) :=
    congrArg fieldRegion dest
  have inRights := g.sourceArgument left
  have inputFits := inRights.1
  have inputAlign := inRights.2.1
  have readInput := inRights.2.2
  have outRights := g.localArgument dst
  have outputFits := outRights.1
  have outputAlign := outRights.2.1
  have writeOutput := outRights.2.2
  exact {
    cpu := u
    pc := childLanding kind pc
    live := entered.status.trans active
    code := entered.memory.symm ▸ text.code
    codeExtent := text.fits
    resultExtent := by change (rightRegion u).Valid; rwa [outputEq]
    inputExtent := by change (leftRegion u).Valid; rwa [sourceEq]
    inputDisjoint := by change (rightRegion u).Disjoint (leftRegion u); rw [outputEq, sourceEq]; exact g.separateArguments dst left distinct
    codeDisjoint := fun p both => text.outsideStack p ⟨(writeOutput p (outputEq ▸ both.1)).1, both.2⟩
    alignedResult := by change (rightRegion u).base.toNat % 8 = 0; rwa [outputEq]
    alignedInput := by change (leftRegion u).base.toNat % 8 = 0; rwa [sourceEq]
    alignedStack := childStackAligned g pc
    alignedReturn := childReturnAligned g pc
    readInput := fun p hit => entered.memory.symm ▸ readInput p (sourceEq ▸ hit)
    writeResult := fun p hit => entered.memory.symm ▸ (writeOutput p (outputEq ▸ hit)).2.2 }



def rootStage : Fin fieldStages.size := ⟨19, by decide⟩

def selectedRootInvocation {base : BitVec 64} {s : State} (active : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt rootStage).startPC)
    (g : PrefixPlacement base s)
    (text : ChildText (Crypto.Ed25519.Freeze.ARM64.image (childBase base .freeze))
      (Crypto.Ed25519.Freeze.ARM64.Standard.imageRegion (childBase base .freeze)) s)
    (offset : Nat) (selected : s.readReg64 .x21 = s.sp + BitVec.ofNat 64 offset)
    (which : offset = 32 ∨ offset = 160) :
    Crypto.Ed25519.Freeze.ARM64.Standard.Invocation (childBase base .freeze) := by
  let u := enterField rootStage s
  have regs := stageArgument_bindings rootStage base s pc
  have entered := fieldStage_arguments_effect rootStage base s pc
  have sourceEq : leftRegion u = localField s offset := by
    exact congrArg fieldRegion (regs.1.trans selected)
  have outputEq : rightRegion u = localField s 96 := by
    exact congrArg fieldRegion regs.2.1
  have sourceSlot : LocalSlot (.pointer .sp offset) := by
    rcases which with rfl | rfl <;> decide
  have distinct : (.pointer .sp 96 : Argument) ≠ .pointer .sp offset := by
    rcases which with rfl | rfl <;> decide
  have rights := g.localArgument sourceSlot
  have output := g.localArgument (a := .pointer .sp 96) (by decide)
  exact {
    cpu := u
    pc := childLanding (by decide) pc
    live := entered.status.trans active
    code := entered.memory.symm ▸ text.code
    codeExtent := text.fits
    resultExtent := by change (rightRegion u).Valid; rw [outputEq]; exact output.1
    inputExtent := by change (leftRegion u).Valid; rw [sourceEq]; exact rights.1
    inputDisjoint := by
      change (rightRegion u).Disjoint (leftRegion u)
      rw [outputEq, sourceEq]
      exact g.separateArguments (by decide) (by rcases which with rfl | rfl <;> decide) distinct
    codeDisjoint := fun p both => text.outsideStack p ⟨(output.2.2 p (by rw [show fieldRegion (Argument.address base s (.pointer .sp 96)) = localField s 96 from rfl, ← outputEq]; exact both.1)).1, both.2⟩
    alignedResult := by change (rightRegion u).base.toNat % 8 = 0; rw [outputEq]; exact output.2.1
    alignedInput := by change (leftRegion u).base.toNat % 8 = 0; rw [sourceEq]; exact rights.2.1
    alignedStack := childStackAligned g pc
    alignedReturn := childReturnAligned g pc
    readInput := fun p hit => entered.memory.symm ▸ (rights.2.2 p (by rw [show fieldRegion (Argument.address base s (.pointer .sp offset)) = localField s offset from rfl, ← sourceEq]; exact hit)).2.1
    writeResult := fun p hit => entered.memory.symm ▸ (output.2.2 p (by rw [show fieldRegion (Argument.address base s (.pointer .sp 96)) = localField s 96 from rfl, ← outputEq]; exact hit)).2.2 }


def outputStage : Fin fieldStages.size := ⟨22, by decide⟩

structure OutputPlacement (base : BitVec 64) (s : State) : Prop where
  extent : (fieldRegion (s.readReg64 .x19 + 96#64)).Valid
  aligned : (s.readReg64 .x19 + 96#64).toNat % 8 = 0
  locals : (fieldRegion (s.readReg64 .x19 + 96#64)).Disjoint (localSlots s)
  code : (fieldRegion (s.readReg64 .x19 + 96#64)).Disjoint
    (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul))
  scratch : (mulScratch s).Disjoint (fieldRegion (s.readReg64 .x19 + 96#64))
  writes : ∀ p, (fieldRegion (s.readReg64 .x19 + 96#64)).Contains p → s.mem.canWrite p 1 = true

def outputInvocation {base : BitVec 64} {s : State}
    (active : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (stageAt outputStage).startPC)
    (g : PrefixPlacement base s) (scratch : MultiplyPlacement base s)
    (text : ChildText (Crypto.Ed25519.FeMul.ARM64.image (childBase base .mul))
      (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul)) s)
    (output : OutputPlacement base s) : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation (childBase base .mul) := by
  let u := enterField outputStage s
  have entered := fieldStage_arguments_effect outputStage base s pc
  have regs := stageArgument_bindings outputStage base s pc
  have l : leftRegion u = localField s 96 := congrArg fieldRegion regs.1
  have r : rightRegion u = localField s 0 := congrArg fieldRegion regs.2.1
  have d : (fieldRegion (u.readReg64 .x2)) = fieldRegion (s.readReg64 .x19 + 96#64) :=
    congrArg fieldRegion (regs.2.2 (by decide))
  have tmp : Crypto.Ed25519.FeMul.ARM64.scratchRegion u = mulScratch s := by
    change (⟨u.sp - 64#64, 64⟩ : Region) = _
    rw [show u.sp = s.sp from entered.stack]
    rfl
  have lhs := g.localRegion 96 (by decide) (by decide)
  have rhs := g.localRegion 0 (by decide) (by decide)
  have lhsScratch : (mulScratch s).Disjoint (localField s 96) :=
    scratch.sourceSeparate g (a := .pointer .sp 96) (by decide)
  have rhsScratch : (mulScratch s).Disjoint (localField s 0) :=
    scratch.sourceSeparate g (a := .pointer .sp 0) (by decide)
  exact {
    cpu := u
    pc := childLanding (by decide) pc
    live := entered.status.trans active
    code := entered.memory.symm ▸ text.code
    codeExtent := text.fits
    resultExtent := d.symm ▸ output.extent
    leftExtent := by change (leftRegion u).Valid; rw [l]; exact lhs.1
    rightExtent := by change (rightRegion u).Valid; rw [r]; exact rhs.1
    separateLeft := by
      change (fieldRegion (u.readReg64 .x2)).Disjoint (leftRegion u)
      rw [d, l]
      exact fun p both => output.locals p ⟨both.1, (lhs.2.2 p both.2).1⟩
    separateRight := by
      change (fieldRegion (u.readReg64 .x2)).Disjoint (rightRegion u)
      rw [d, r]
      exact fun p both => output.locals p ⟨both.1, (rhs.2.2 p both.2).1⟩
    codeDisjoint := d.symm ▸ output.code
    alignedResult := by
      change (fieldRegion (u.readReg64 .x2)).base.toNat % 8 = 0
      rw [d]
      exact output.aligned
    alignedLeft := by change (leftRegion u).base.toNat % 8 = 0; rw [l]; exact lhs.2.1
    alignedRight := by change (rightRegion u).base.toNat % 8 = 0; rw [r]; exact rhs.2.1
    alignedStack := childStackAligned g pc
    alignedReturn := childReturnAligned g pc
    readLeft := fun p hit => entered.memory.symm ▸ (lhs.2.2 p (l ▸ hit)).2.1
    readRight := fun p hit => entered.memory.symm ▸ (rhs.2.2 p (r ▸ hit)).2.1
    writeResult := fun p hit => entered.memory.symm ▸ output.writes p (d ▸ hit)
    stackExtent := tmp.symm ▸ scratch.extent
    stackLeftDisjoint := by change (Crypto.Ed25519.FeMul.ARM64.scratchRegion u).Disjoint (leftRegion u); rwa [tmp, l]
    stackRightDisjoint := by change (Crypto.Ed25519.FeMul.ARM64.scratchRegion u).Disjoint (rightRegion u); rwa [tmp, r]
    stackResultDisjoint := by change (Crypto.Ed25519.FeMul.ARM64.scratchRegion u).Disjoint (fieldRegion (u.readReg64 .x2)); rw [tmp, d]; exact output.scratch
    stackCodeDisjoint := tmp.symm ▸ scratch.outsideCode
    readStack := fun p hit => entered.memory.symm ▸ scratch.read p (tmp ▸ hit)
    writeStack := fun p hit => entered.memory.symm ▸ scratch.write p (tmp ▸ hit) }


namespace Pow
open Crypto.Ed25519.FePow.ARM64
open EthLib.Base.ByteOrder (ofLE)

structure Placement (base : BitVec 64) (s : State) : Prop where
  fits : stackBound ≤ s.sp.toNat
  locals : (stackArea s).Disjoint (localSlots s)
  wrapper : (stackArea s).Disjoint (wrapperArea (childBase base .pow))
  multiplier : (stackArea s).Disjoint (productArea (childBase base .pow))
  exponent : (stackArea s).Disjoint (literalField base exponentOffset)
  coefficient : (stackArea s).Disjoint (literalField base coefficientOffset)
  sqrtMinusOne : (stackArea s).Disjoint (literalField base sqrtMinusOneOffset)
  read : ∀ p, (stackArea s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (stackArea s).Contains p → s.mem.canWrite p 1 = true

set_option maxRecDepth 16000 in
theorem argumentSlots :
    ∀ i : Fin fieldStages.size, (stageAt i).operation = .pow →
      (stageAt i).argument .x0 = .pointer .sp 192 ∧
      (stageAt i).argument .x1 = .literal exponentOffset := by decide +kernel

theorem productImageBase (base : BitVec 64) :
    (productArea (childBase base .pow)).base = childBase base .mul := by
  simp [productArea, childBase, FieldOperation.offset, BitVec.add_assoc,
    Crypto.Ed25519.FePow.ARM64.multiplierOffset, powOffset, mulOffset]

def prefixInvocation {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (kind : (stageAt i).operation = .pow) (active : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (g : PrefixPlacement base s) (stage : LocalStage i) (scratch : Placement base s)
    (powText : ChildText (powerProgram (childBase base .pow)) (wrapperArea (childBase base .pow)) s)
    (mulText : ChildText (Crypto.Ed25519.FeMul.ARM64.image (productArea (childBase base .pow)).base)
      (productArea (childBase base .pow)) s)
    (literal : ofLE (fieldAt s (base + BitVec.ofNat 64 exponentOffset)) < 2 ^ 255) :
    Call (childBase base .pow) := by
  let u := enterField i s
  have notFreeze : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  have arguments := binaryPrefixArguments g stage notFreeze pc
  have operands := arguments.1
  have dst := arguments.2
  have entered := fieldStage_arguments_effect i base s pc
  have uMem : u.mem = s.mem := entered.memory
  have uSp : u.sp = s.sp := entered.stack
  have sameStack : stackArea u = stackArea s := by simp only [stackArea, uSp]
  have regs := stageArgument_bindings i base s pc
  have inReg := regs.1
  have expReg := regs.2.1
  have concrete := argumentSlots i kind
  have inArg := concrete.1
  have expArg := concrete.2
  have inputEq : inputArea u = localField s 192 := by
    unfold inputArea
    rw [show u.readReg64 .x0 = _ from inReg, inArg]
    rfl
  have expEq : exponentArea u = literalField base exponentOffset := by
    unfold exponentArea
    rw [show u.readReg64 .x1 = _ from expReg, expArg]
    rfl
  have inputInside (p : BitVec 64) (hit : (inputArea u).Contains p) : (localSlots s).Contains p :=
    ((g.localRegion 192 (by decide) (by decide)).2.2 p (inputEq ▸ hit)).1
  exact {
    cpu := u
    entry := childLanding kind pc
    running := entered.status.trans active
    wrapper := uMem.symm ▸ powText.code
    multiplier := uMem.symm ▸ mulText.code
    wrapperValid := powText.fits
    productValid := mulText.fits
    inputValid := operands.leftFits
    exponentValid := operands.rightFits
    outputValid := operands.resultFits
    inputAligned := operands.leftAligned
    exponentAligned := operands.rightAligned
    outputAligned := operands.resultAligned
    stackAligned := childStackAligned g pc
    stackFits := uSp.symm ▸ scratch.fits
    returnAligned := childReturnAligned g pc
    exponentFits := by simpa only [fieldAt, uMem, expEq] using literal
    stackWrapper := sameStack.symm ▸ scratch.wrapper
    stackMultiplier := sameStack.symm ▸ scratch.multiplier
    stackInput := fun p hit => scratch.locals p ⟨sameStack ▸ hit.1, inputInside p hit.2⟩
    stackExponent := sameStack.symm ▸ expEq.symm ▸ scratch.exponent
    stackOutput := fun p hit => scratch.locals p ⟨sameStack ▸ hit.1, dst p hit.2⟩
    outputWrapper := fun p hit => powText.outsideStack p ⟨dst p hit.1, hit.2⟩
    outputMultiplier := fun p hit => mulText.outsideStack p ⟨dst p hit.1, hit.2⟩
    outputInput := operands.separateLeft
    outputExponent := operands.separateRight
    inputRead := operands.readLeft
    exponentRead := operands.readRight
    outputWrite := operands.writeResult
    stackRead := fun p hit => uMem.symm ▸ scratch.read p (sameStack ▸ hit)
    stackWrite := fun p hit => uMem.symm ▸ scratch.write p (sameStack ▸ hit) }

end Pow


end Crypto.Ed25519.PointDecode.ARM64
