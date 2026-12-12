import Proofs.Ed25519PointDecode.RISCV64FieldSlots
import Proofs.Ed25519PointDecode.RISCV64FieldChildren
import Proofs.Ed25519PointEncode.RISCV64FieldAreas

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (alignedOffset)

def childBase (base : Addr) (op : FieldOperation) : Addr := base + BitVec.ofNat 64 op.offset
def childEntry (s : CPU) (i : Fin candidateStages.size) : CPU := execute (stageCode i) s
def destination (s : CPU) (op : FieldOperation) : Addr := s.reg (if op = .freeze then 11#5 else 12#5)

structure PrefixArguments (base : Addr) (s : CPU) (i : Fin candidateStages.size) : Prop where
  memory : (childEntry s i).mem = s.mem
  pc : (childEntry s i).pc = childBase base (stageAt i).call
  aligned : (childBase base (stageAt i).call).toNat % 8 = 0
  sp : (childEntry s i).reg 2#5 = s.reg 2#5
  stackAligned : ((childEntry s i).reg 2#5).toNat % 16 = 0
  returnAligned : ((childEntry s i).reg 1#5).toNat % 2 = 0
  out : let r := fieldRegion (destination (childEntry s i) (stageAt i).call)
    r.Valid ∧ r.base.toNat % 8 = 0 ∧
      ∀ p, r.Contains p → (⟨s.reg 2#5, 352⟩ : Region).Contains p ∧ (childEntry s i).mem.canWrite p 1 = true
  left : let r := fieldRegion ((childEntry s i).reg 10#5)
    r.Valid ∧ r.base.toNat % 8 = 0 ∧
      (∀ p, r.Contains p → (childEntry s i).mem.canRead p 1 = true) ∧
      (fieldRegion (destination (childEntry s i) (stageAt i).call)).Disjoint r
  right : (stageAt i).call ≠ .freeze → let r := fieldRegion ((childEntry s i).reg 11#5)
    r.Valid ∧ r.base.toNat % 8 = 0 ∧
      (∀ p, r.Contains p → (childEntry s i).mem.canRead p 1 = true) ∧
      (fieldRegion (destination (childEntry s i) (stageAt i).call)).Disjoint r

set_option maxRecDepth 16000 in
theorem prefixArguments {base : Addr} {s : CPU} (i : Fin candidateStages.size)
    (localStage : LocalStage i) (place : PrefixFieldPlacement base s)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) : PrefixArguments base s i := by
  let stage := stageAt i
  let entered := childEntry s i
  obtain ⟨dst, lhs, rhs⟩ := local_stage_slots i localStage
  obtain ⟨_, _, separateL, separateR⟩ := stage_slots i
  have args := stage_argument_effect base i s pc
  obtain ⟨left, right, third⟩ := stage_input_binding base s i pc
  have out : destination entered stage.call = stage.writeSlot.address base s := by
    unfold destination FieldStage.writeSlot
    by_cases isFreeze : stage.call = .freeze
    · simpa only [isFreeze, if_pos] using right
    · simpa only [if_neg isFreeze] using third isFreeze
  have baseAlignment : (childBase base stage.call).toNat % 8 = 0 := by
    apply alignedOffset _ _ place.baseAligned
    cases stage.call <;> decide +kernel
  have ra : (entered.reg 1#5).toNat % 2 = 0 := by
    rw [show entered.reg 1#5 = _ from args.link]
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have even := place.baseAligned
    have suffix : ∀ j : Fin candidateStages.size,
        (BitVec.ofNat 64 ((stageAt j).callPC + 4)).toNat % 2 = 0 := by decide +kernel
    have h := suffix i
    omega
  refine ⟨args.memory, args.pc, baseAlignment, args.stack,
    args.stack.symm ▸ place.stackAligned, ra, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ ∀ p, (fieldRegion (destination entered stage.call)).Contains p → _
    rw [out]
    obtain ⟨fit, align, contents⟩ := place.localSlots dst
    exact ⟨fit, align, fun p present => ⟨(contents p present).1, args.memory.symm ▸ (contents p present).2.2⟩⟩
  · change (fieldRegion (entered.reg 10#5)).Valid ∧ _
    rw [show entered.reg 10#5 = _ from left]
    obtain ⟨fit, align, read⟩ := place.sourceSlots lhs
    exact ⟨fit, align, fun p hit => args.memory.symm ▸ read p hit,
      out.symm ▸ place.separateSlots dst lhs (Ne.symm separateL)⟩
  · intro binary
    change (fieldRegion (entered.reg 11#5)).Valid ∧ _
    rw [show entered.reg 11#5 = _ from right]
    obtain ⟨fit, align, read⟩ := place.sourceSlots (rhs binary)
    exact ⟨fit, align, fun p hit => args.memory.symm ▸ read p hit,
      out.symm ▸ place.separateSlots dst (rhs binary) (Ne.symm (separateR binary).2)⟩

theorem PrefixArguments.entryPC {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (args : PrefixArguments base s i) (op : FieldOperation) (selected : (stageAt i).call = op) :
    (childEntry s i).pc = childBase base op := selected ▸ args.pc

theorem PrefixArguments.childAligned {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (args : PrefixArguments base s i) (op : FieldOperation) (selected : (stageAt i).call = op) :
    (childBase base op).toNat % 8 = 0 := selected ▸ args.aligned

theorem PrefixArguments.outsideCode {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (args : PrefixArguments base s i) {code : Region}
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint code) :
    (fieldRegion (destination (childEntry s i) (stageAt i).call)).Disjoint code := by
  intro p both
  exact stackCode p ⟨(args.out.2.2 p both.1).1, both.2⟩

def addPrefixCall {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (args : PrefixArguments base s i) (selected : (stageAt i).call = .add)
    (text : CallerText Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add) 170 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .add, 170⟩) :
    Crypto.Ed25519.Add.RISCV64.Standard.Invocation (childBase base .add) := by
  have isBinary : (stageAt i).call ≠ .freeze := by rw [selected]; decide
  have outAddr : destination (childEntry s i) (stageAt i).call = (childEntry s i).reg 12#5 := by
    simp [destination, isBinary]
  have out := args.out
  have left := args.left
  have right := args.right isBinary
  have separateCode := args.outsideCode stackCode
  simp only [outAddr] at out left right separateCode
  exact {
    cpu := childEntry s i
    pc := args.entryPC .add selected
    code := text.loaded
    baseAligned := args.childAligned .add selected
    stackAligned := args.stackAligned
    resultAligned := out.2.1
    leftAligned := left.2.1
    rightAligned := right.2.1
    returnAligned := args.returnAligned
    codeExtent := text.ram.noWrap
    resultExtent := out.1
    leftExtent := left.1
    rightExtent := right.1
    leftDisjoint := left.2.2.2
    rightDisjoint := right.2.2.2
    separateCode := separateCode
    executable := text.exec
    writable := fun p hit => (out.2.2 p hit).2
    leftReadable := left.2.2.1
    rightReadable := right.2.2.1 }

def subPrefixCall {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (args : PrefixArguments base s i) (selected : (stageAt i).call = .sub)
    (text : CallerText Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub) 200 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .sub, 200⟩) :
    Crypto.Ed25519.Sub.RISCV64.Standard.Invocation (childBase base .sub) := by
  have isBinary : (stageAt i).call ≠ .freeze := by rw [selected]; decide
  have outAddr : destination (childEntry s i) (stageAt i).call = (childEntry s i).reg 12#5 := by
    simp [destination, isBinary]
  have out := args.out
  have left := args.left
  have right := args.right isBinary
  have separateCode := args.outsideCode stackCode
  simp only [outAddr] at out left right separateCode
  exact {
    cpu := childEntry s i
    pc := args.entryPC .sub selected
    code := text.loaded
    baseAligned := args.childAligned .sub selected
    stackAligned := args.stackAligned
    resultAligned := out.2.1
    leftAligned := left.2.1
    rightAligned := right.2.1
    returnAligned := args.returnAligned
    codeExtent := text.ram.noWrap
    resultExtent := out.1
    leftExtent := left.1
    rightExtent := right.1
    leftDisjoint := left.2.2.2
    rightDisjoint := right.2.2.2
    separateCode := separateCode
    executable := text.exec
    writable := fun p hit => (out.2.2 p hit).2
    leftReadable := left.2.2.1
    rightReadable := right.2.2.1 }

set_option maxRecDepth 16000 in
def freezePrefixCall {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (args : PrefixArguments base s i) (selected : (stageAt i).call = .freeze)
    (text : CallerText Crypto.Ed25519.Freeze.riscvInstructions (childBase base .freeze) 186 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .freeze, 186⟩) :
    Crypto.Ed25519.Freeze.RISCV64.Standard.Invocation (childBase base .freeze) := by
  have outAddr : destination (childEntry s i) (stageAt i).call = (childEntry s i).reg 11#5 := by
    simp [destination, selected]
  have out := args.out
  have left := args.left
  have separateCode := args.outsideCode stackCode
  simp only [outAddr] at out left separateCode
  exact {
    cpu := childEntry s i
    pc := args.entryPC .freeze selected
    code := text.loaded
    baseAligned := args.childAligned .freeze selected
    stackAligned := args.stackAligned
    resultAligned := out.2.1
    inputAligned := left.2.1
    returnAligned := args.returnAligned
    codeExtent := text.ram.noWrap
    resultExtent := out.1
    inputExtent := left.1
    separateInput := left.2.2.2
    separateCode := separateCode
    executable := text.exec
    writable := fun p hit => (out.2.2 p hit).2
    inputReadable := left.2.2.1 }

def multiplyScratch (s : CPU) : Region := ⟨s.reg 2#5 - 64#64, 64⟩

structure MultiplyScratch (base : Addr) (s : CPU) : Prop where
  valid : (multiplyScratch s).Valid
  left : ∀ arg, SourceSlot arg → (multiplyScratch s).Disjoint (fieldRegion (arg.address base s))
  out : (multiplyScratch s).Disjoint ⟨s.reg 2#5, 352⟩
  code : (multiplyScratch s).Disjoint ⟨childBase base .mul, 670⟩
  read : ∀ p, (multiplyScratch s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (multiplyScratch s).Contains p → s.mem.canWrite p 1 = true

set_option maxRecDepth 16000 in
def multiplyPrefixCall {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (localStage : LocalStage i) (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (args : PrefixArguments base s i) (selected : (stageAt i).call = .mul)
    (text : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670 (childEntry s i))
    (stackCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .mul, 670⟩)
    (room : MultiplyScratch base s) :
    Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation (childBase base .mul) := by
  have isBinary : (stageAt i).call ≠ .freeze := by rw [selected]; decide
  have outAddr : destination (childEntry s i) (stageAt i).call = (childEntry s i).reg 12#5 := by
    simp [destination, isBinary]
  have out := args.out
  have left := args.left
  have right := args.right isBinary
  have separateCode := args.outsideCode stackCode
  simp only [outAddr] at out left right separateCode
  have scratchEq : Crypto.Ed25519.FeMul.RISCV64.scratchRegion (childEntry s i) = multiplyScratch s := by
    change (⟨(childEntry s i).reg 2#5 - 64#64, 64⟩ : Region) = _
    rw [args.sp]
    rfl
  have bindings := stage_input_binding base s i pc
  have leftAddress := bindings.1
  have rightAddress := bindings.2.1
  have preserveL : (multiplyScratch s).Disjoint (fieldRegion ((childEntry s i).reg 10#5)) := by
    rw [show (childEntry s i).reg 10#5 = _ from leftAddress]
    exact room.left _ (local_stage_slots i localStage).2.1
  have preserveR : (multiplyScratch s).Disjoint (fieldRegion ((childEntry s i).reg 11#5)) := by
    rw [show (childEntry s i).reg 11#5 = _ from rightAddress]
    exact room.left _ ((local_stage_slots i localStage).2.2 isBinary)
  have preserveOut : (multiplyScratch s).Disjoint (fieldRegion ((childEntry s i).reg 12#5)) := by
    intro p both
    exact room.out p ⟨both.1, (out.2.2 p both.2).1⟩
  exact {
    cpu := childEntry s i
    pc := args.entryPC .mul selected
    code := text.loaded
    baseAligned := args.childAligned .mul selected
    stackAligned := args.stackAligned
    resultAligned := out.2.1
    leftAligned := left.2.1
    rightAligned := right.2.1
    returnAligned := args.returnAligned
    codeExtent := text.ram.noWrap
    resultExtent := out.1
    leftExtent := left.1
    rightExtent := right.1
    separateLeft := left.2.2.2
    separateRight := right.2.2.2
    separateCode := separateCode
    executable := text.exec
    writable := fun p hit => (out.2.2 p hit).2
    leftReadable := left.2.2.1
    rightReadable := right.2.2.1
    scratchExtent := scratchEq.symm ▸ room.valid
    scratchLeft := scratchEq.symm ▸ preserveL
    scratchRight := scratchEq.symm ▸ preserveR
    scratchOutput := scratchEq.symm ▸ preserveOut
    scratchCode := scratchEq.symm ▸ room.code
    scratchReadable := fun p hit => args.memory.symm ▸ room.read p (scratchEq ▸ hit)
    scratchWritable := fun p hit => args.memory.symm ▸ room.write p (scratchEq ▸ hit) }

open Crypto.Ed25519.FePow.RISCV64 (ByteArea fieldAt)
open EthLib.Base.ByteOrder (ofLE)

def powerScratch (s : CPU) : Region := ⟨s.reg 2#5 - 272#64, 272⟩

structure PowerScratch (base : Addr) (s : CPU) : Prop where
  extent : 272 ≤ (s.reg 2#5).toNat
  area : ByteArea s (powerScratch s).base 272
  inputs : ∀ arg, SourceSlot arg → (powerScratch s).Disjoint (fieldRegion (arg.address base s))
  locals : (powerScratch s).Disjoint ⟨s.reg 2#5, 352⟩
  code : (powerScratch s).Disjoint ⟨childBase base .pow, 196⟩
  multiplier : (powerScratch s).Disjoint ⟨childBase base .mul, 670⟩
  keepsCode : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .pow, 196⟩
  keepsMultiplier : (⟨s.reg 2#5, 352⟩ : Region).Disjoint ⟨childBase base .mul, 670⟩

set_option maxRecDepth 16000 in
def powerPrefixCall {base : Addr} {s : CPU} {i : Fin candidateStages.size}
    (early : i.val < 18) (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (args : PrefixArguments base s i) (selected : (stageAt i).call = .pow)
    (text : CallerText Crypto.Ed25519.FePow.RISCV64.instructions (childBase base .pow) 196 (childEntry s i))
    (mulText : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .mul) 670 (childEntry s i))
    (room : PowerScratch base s)
    (inputRAM : RAMWindow ((childEntry s i).reg 10#5) 32)
    (exponentRAM : RAMWindow ((childEntry s i).reg 11#5) 32)
    (outputRAM : RAMWindow ((childEntry s i).reg 12#5) 32)
    (exponentFits : ofLE (fieldAt (childEntry s i) ((childEntry s i).reg 11#5)) < 2^255) :
    Crypto.Ed25519.FePow.RISCV64.Call (childBase base .pow) := by
  let u := childEntry s i
  have isBinary : (stageAt i).call ≠ .freeze := by rw [selected]; decide
  have outAddr : destination (childEntry s i) (stageAt i).call = (childEntry s i).reg 12#5 := by
    simp [destination, isBinary]
  have out := args.out
  have left := args.left
  have right := args.right isBinary
  have code := args.outsideCode room.keepsCode
  have mulCode := args.outsideCode room.keepsMultiplier
  simp only [outAddr] at out left right code mulCode
  have bindings := stage_input_binding base s i pc
  have leftAddress := bindings.1
  have rightAddress := bindings.2.1
  have preserveL : (powerScratch s).Disjoint (fieldRegion (u.reg 10#5)) := by
    rw [show u.reg 10#5 = _ from leftAddress]
    exact room.inputs _ (prefix_slots i early).2.1
  have preserveR : (powerScratch s).Disjoint (fieldRegion (u.reg 11#5)) := by
    rw [show u.reg 11#5 = _ from rightAddress]
    exact room.inputs _ ((prefix_slots i early).2.2 isBinary)
  have preserveOut : (powerScratch s).Disjoint (fieldRegion (u.reg 12#5)) := by
    intro p both
    exact room.locals p ⟨both.1, (out.2.2 p both.2).1⟩
  have point : childBase base .pow + 400#64 = childBase base .mul := by
    simp [childBase, FieldOperation.offset, powOffset, mulOffset, BitVec.add_assoc]
  have powerEven : (childBase base .pow).toNat % 2 = 0 := by
    have align := args.childAligned .pow selected
    omega
  have scratchEq : Crypto.Ed25519.FePow.RISCV64.stackRegion u = powerScratch s := by
    change (⟨u.reg 2#5 - 272#64, 272⟩ : Region) = _
    rw [show u.reg 2#5 = _ from args.sp]
    rfl
  have childRoom : ByteArea u (Crypto.Ed25519.FePow.RISCV64.stackRegion u).base 272 := by
    rw [scratchEq]
    exact ⟨room.area.ram, room.area.aligned,
      fun j h => args.memory.symm ▸ room.area.read j h,
      fun j h => args.memory.symm ▸ room.area.write j h⟩
  have mulRegion : Crypto.Ed25519.FePow.RISCV64.multiplierRegion (childBase base .pow) =
      ⟨childBase base .mul, 670⟩ := by unfold Crypto.Ed25519.FePow.RISCV64.multiplierRegion; rw [point]
  exact {
    cpu := u
    entry := args.entryPC .pow selected
    even := powerEven
    text := text
    multiplier := point.symm ▸ mulText
    stack := childRoom
    stackAligned := args.stackAligned
    stackFits := args.sp.symm ▸ room.extent
    inputRAM := inputRAM
    exponentRAM := exponentRAM
    outputRAM := outputRAM
    inputAligned := left.2.1
    exponentAligned := right.2.1
    outputAligned := out.2.1
    exponentFits := exponentFits
    returnEven := args.returnAligned
    stackInput := scratchEq.symm ▸ preserveL
    stackExponent := scratchEq.symm ▸ preserveR
    stackOutput := scratchEq.symm ▸ preserveOut
    stackCode := scratchEq.symm ▸ room.code
    stackMultiplier := scratchEq.symm ▸ mulRegion.symm ▸ room.multiplier
    outputInput := left.2.2.2
    outputExponent := right.2.2.2
    outputCode := code
    outputMultiplier := mulRegion.symm ▸ mulCode
    inputRead := left.2.2.1
    exponentRead := right.2.2.1
    outputWrite := fun p hit => (out.2.2 p hit).2 }

end Crypto.Ed25519.PointDecode.RISCV64
