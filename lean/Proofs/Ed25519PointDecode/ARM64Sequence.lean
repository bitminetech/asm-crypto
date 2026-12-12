import Proofs.Ed25519PointDecode.ARM64ChildTrace
import Proofs.Ed25519PointDecode.ARM64FieldValues
import Proofs.Ed25519PointDecode.RISCV64PrefixState
import Proofs.Ed25519PointDouble.ARM64Replay

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open PointEncode (Encoding)

inductive Routine where
  | decoder
  | child (op : FieldOperation)

def imageAt (base : BitVec 64) : Routine → Program
  | .decoder => program base
  | .child .mul => Crypto.Ed25519.FeMul.ARM64.image (childBase base .mul)
  | .child .add => Crypto.Ed25519.Add.ARM64.image (childBase base .add)
  | .child .sub => Crypto.Ed25519.Sub.ARM64.image (childBase base .sub)
  | .child .freeze => Crypto.Ed25519.Freeze.ARM64.image (childBase base .freeze)
  | .child .pow => Crypto.Ed25519.FePow.ARM64.powerProgram (childBase base .pow)

private theorem widenLinked {A B : Type} {source : A → Program} {target : B → Program}
    (tag : A → B) (images : ∀ a, source a = target (tag a))
    {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution source s events out) : LinkedExecution target s events out := by
  induction path with
  | nil _ live => exact .nil _ live
  | @step s u op k tail allowed live declared fetched rest ih =>
    rw [images k] at declared fetched
    exact .step allowed live declared fetched ih

theorem liftPow {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution (Crypto.Ed25519.FePow.ARM64.imageAt (childBase base .pow)) s events out) :
    LinkedExecution (imageAt base) s events out := by
  let tag : Crypto.Ed25519.FePow.ARM64.Routine → Routine
    | .wrapper => .child .pow
    | .multiplier => .child .mul
  apply widenLinked tag _ path
  intro k
  cases k
  · rfl
  · change Crypto.Ed25519.FeMul.ARM64.image
      (Crypto.Ed25519.FePow.ARM64.productArea (childBase base .pow)).base = _
    rw [Pow.productImageBase]
    rfl

def nextFieldMemory (base : BitVec 64) (i : Fin fieldStages.size) (s : State) : Encoding :=
  let stage := stageAt i
  RISCV64.resultBytes stage.operation.shared (fieldAt s ((stage.argument .x0).address base s))
    (fieldAt s ((stage.argument .x1).address base s))

theorem stageDestination {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) :
    (enterField i s).readReg64 (if (stageAt i).operation = .freeze then .x1 else .x2) =
      ((stageAt i).destination).address base s := by
  obtain ⟨_, right, out⟩ := stageArgument_bindings i base s pc
  unfold FieldStage.destination
  by_cases freeze : (stageAt i).operation = .freeze
  · simpa only [if_pos freeze] using right
  · simpa only [if_neg freeze] using out freeze

def stageScratch (i : Fin fieldStages.size) (s : State) (p : BitVec 64) : Prop :=
  ((stageAt i).operation = .mul ∧ (mulScratch s).Contains p) ∨
  ((stageAt i).operation = .pow ∧ (Crypto.Ed25519.FePow.ARM64.stackArea s).Contains p)

set_option maxRecDepth 20000

def childInstructionBound : Nat := max 512 Crypto.Ed25519.FePow.ARM64.instructionBound

private theorem fieldDispatchCount (i : Fin fieldStages.size) :
    ((stageAt i).arguments ++ [(stageAt i).callInstruction]).length ≤ 8 := by
  rw [List.length_append, List.length_singleton]
  fin_cases i <;> decide +kernel

theorem fieldCount {i : Fin fieldStages.size} {a b : List InstructionObservation}
    (front : a.length = ((stageAt i).arguments ++ [(stageAt i).callInstruction]).length)
    (child : b.length ≤ childInstructionBound) : (a ++ b).length ≤ childInstructionBound + 8 := by
  have count := fieldDispatchCount i
  rw [List.length_append]
  omega

structure FieldRun (base : BitVec 64) (i : Fin fieldStages.size) (s out : FramedCPU) where
  events : List InstructionObservation
  count : events.length ≤ childInstructionBound + 8
  native : LinkedExecution (imageAt base) s.cpu events out.cpu
  observed : StageTrace base i s events
  fpcr : out.fpcr = s.fpcr
  abi : ChildABI s.cpu (enterField i s.cpu) out.cpu
    (base + BitVec.ofNat 64 ((stageAt i).callPC + 4))
  bytes : fieldAt out.cpu (((stageAt i).destination).address base s.cpu) = nextFieldMemory base i s.cpu
  keeps : ∀ p, ¬(fieldRegion (((stageAt i).destination).address base s.cpu)).Contains p →
    ¬stageScratch i s.cpu p → out.cpu.mem.cells p = s.cpu.mem.cells p

structure PrefixContext (base : BitVec 64) (s : State) : Prop where
  slots : PrefixPlacement base s
  wrapper : (program base).CodeLoaded s.mem
  mul : ChildText (imageAt base (.child .mul))
    (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul)) s
  add : ChildText (imageAt base (.child .add))
    (Crypto.Ed25519.Add.ARM64.Standard.imageRegion (childBase base .add)) s
  sub : ChildText (imageAt base (.child .sub))
    (Crypto.Ed25519.Sub.ARM64.Standard.imageRegion (childBase base .sub)) s
  freeze : ChildText (imageAt base (.child .freeze))
    (Crypto.Ed25519.Freeze.ARM64.Standard.imageRegion (childBase base .freeze)) s
  pow : ChildText (imageAt base (.child .pow))
    (Crypto.Ed25519.FePow.ARM64.wrapperArea (childBase base .pow)) s
  mulScratch : MultiplyPlacement base s
  powScratch : Pow.Placement base s

private theorem PrefixContext.powMulText {base : BitVec 64} {s : State} (c : PrefixContext base s) :
    ChildText
      (Crypto.Ed25519.FeMul.ARM64.image (Crypto.Ed25519.FePow.ARM64.productArea (childBase base .pow)).base)
      (Crypto.Ed25519.FePow.ARM64.productArea (childBase base .pow)) s := by
  have eq : Crypto.Ed25519.FePow.ARM64.productArea (childBase base .pow) =
      Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul) := by
    exact congrArg (fun x => (⟨x, 608⟩ : Region)) (Pow.productImageBase base)
  rw [Pow.productImageBase, eq]
  exact c.mul

private theorem joinStage {base : BitVec 64} {i : Fin fieldStages.size} {s : FramedCPU}
    {u : State} {a b : List InstructionObservation}
    (front : FramedReplay (program base) s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) a
      ⟨enterField i s.cpu, s.fpcr⟩)
    (body : LinkedExecution (imageAt base) (enterField i s.cpu) b u) :
    LinkedExecution (imageAt base) s.cpu (a ++ b) u :=
  (front.toLinked (images := imageAt base) (tag := .decoder)).append body


private theorem powerResume : ∀ i : Fin fieldStages.size,
    (stageAt i).operation = .pow → (stageAt i).callPC + 4 = 288 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem PrefixContext.stage {base : BitVec 64} {s : FramedCPU} {i : Fin fieldStages.size}
    (c : PrefixContext base s.cpu) (localStage : LocalStage i) (live : s.cpu.status = .Running)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (exponent : EthLib.Base.ByteOrder.ofLE (fieldAt s.cpu (base + BitVec.ofNat 64 exponentOffset)) < 2^255) :
    ∃ out, Nonempty (FieldRun base i s out) := by
  have mem : (enterField i s.cpu).mem = s.cpu.mem := (fieldStage_arguments_effect i base s.cpu pc).memory
  have stack : (enterField i s.cpu).sp = s.cpu.sp := (fieldStage_arguments_effect i base s.cpu pc).stack
  obtain ⟨lo, hi, _⟩ := stageArgument_bindings i base s.cpu pc
  have into := stageDestination pc
  cases kind : (stageAt i).operation with
  | mul =>
    let child := multiplyPrefixInvocation kind live pc c.slots localStage c.mulScratch c.mul
    obtain ⟨out, a, b, front, body, result, abi, frame⟩ :=
      multiplyStage_framed i base s pc c.wrapper live child rfl
    have run := joinStage front (body.toLinked (images := imageAt base) (tag := .child .mul))
    have value := multiplyFieldValue (c := child) mem result
    have dst : child.cpu.readReg64 .x2 = ((stageAt i).destination).address base s.cpu := by
      simpa only [kind, reduceCtorEq, if_false] using into
    change fieldAt out (child.cpu.readReg64 .x2) = _ at value
    rw [dst] at value
    have leftArg : child.cpu.readReg64 .x0 = ((stageAt i).argument .x0).address base s.cpu := lo
    have rightArg : child.cpu.readReg64 .x1 = ((stageAt i).argument .x1).address base s.cpu := hi
    rw [leftArg, rightArg] at value
    refine ⟨⟨out, s.fpcr⟩, ⟨⟨a ++ b, fieldCount front.count (body.count.le.trans ((by decide : Crypto.Ed25519.FeMul.ARM64.program.length ≤ 512).trans (Nat.le_max_left _ _))), run, ⟨pc, a, b, front, kind.symm ▸ FieldTrace.mul body.toReplay, rfl⟩, rfl, abi, ?_, ?_⟩⟩⟩
    · simpa only [nextFieldMemory, kind, FieldOperation.shared, RISCV64.resultBytes] using value
    · intro p notOutput notScratch
      apply frame p
      intro h
      change (fieldRegion (child.cpu.readReg64 .x2)).Contains p ∨
        (⟨child.cpu.sp - 64#64, 64⟩ : Region).Contains p at h
      rcases h with h | h
      · exact notOutput (dst ▸ h)
      · have same : child.cpu.sp = s.cpu.sp := stack
        exact notScratch (.inl ⟨kind, by simpa only [ARM64.mulScratch, same] using h⟩)
  | add =>
    let child := addPrefixInvocation kind live pc c.slots localStage c.add
    obtain ⟨out, a, b, front, body, result, abi, frame⟩ :=
      addStage_framed i base s pc c.wrapper live child rfl
    have run := joinStage front (body.toLinked (images := imageAt base) (tag := .child .add))
    have value := addFieldValue (c := child) mem result
    have dst : child.cpu.readReg64 .x2 = ((stageAt i).destination).address base s.cpu := by
      simpa only [kind, reduceCtorEq, if_false] using into
    change fieldAt out (child.cpu.readReg64 .x2) = _ at value
    rw [dst] at value
    have leftArg : child.cpu.readReg64 .x0 = ((stageAt i).argument .x0).address base s.cpu := lo
    have rightArg : child.cpu.readReg64 .x1 = ((stageAt i).argument .x1).address base s.cpu := hi
    rw [leftArg, rightArg] at value
    refine ⟨⟨out, s.fpcr⟩, ⟨⟨a ++ b, fieldCount front.count (body.count.le.trans ((by decide : Crypto.Ed25519.Add.ARM64.program.length ≤ 512).trans (Nat.le_max_left _ _))), run, ⟨pc, a, b, front, kind.symm ▸ FieldTrace.add body.toReplay, rfl⟩, rfl, abi, ?_, ?_⟩⟩⟩
    · simpa only [nextFieldMemory, kind, FieldOperation.shared, RISCV64.resultBytes] using value
    · intro p notOutput notScratch
      apply frame p
      intro h
      change (fieldRegion (child.cpu.readReg64 .x2)).Contains p at h
      exact notOutput (dst ▸ h)
  | sub =>
    let child := subtractPrefixInvocation kind live pc c.slots localStage c.sub
    obtain ⟨out, a, b, front, body, result, abi, frame⟩ :=
      subtractStage_framed i base s pc c.wrapper live child rfl
    have run := joinStage front (body.toLinked (images := imageAt base) (tag := .child .sub))
    have value := subtractFieldValue (c := child) mem result
    have dst : child.cpu.readReg64 .x2 = ((stageAt i).destination).address base s.cpu := by
      simpa only [kind, reduceCtorEq, if_false] using into
    change fieldAt out (child.cpu.readReg64 .x2) = _ at value
    rw [dst] at value
    have leftArg : child.cpu.readReg64 .x0 = ((stageAt i).argument .x0).address base s.cpu := lo
    have rightArg : child.cpu.readReg64 .x1 = ((stageAt i).argument .x1).address base s.cpu := hi
    rw [leftArg, rightArg] at value
    refine ⟨⟨out, s.fpcr⟩, ⟨⟨a ++ b, fieldCount front.count (body.count.le.trans ((by decide : Crypto.Ed25519.Sub.ARM64.program.length ≤ 512).trans (Nat.le_max_left _ _))), run, ⟨pc, a, b, front, kind.symm ▸ FieldTrace.sub body.toReplay, rfl⟩, rfl, abi, ?_, ?_⟩⟩⟩
    · simpa only [nextFieldMemory, kind, FieldOperation.shared, RISCV64.resultBytes] using value
    · intro p notOutput notScratch
      apply frame p
      intro h
      change (fieldRegion (child.cpu.readReg64 .x2)).Contains p at h
      exact notOutput (dst ▸ h)
  | freeze =>
    let child := freezePrefixInvocation kind live pc c.slots localStage c.freeze
    obtain ⟨out, a, b, front, body, result, abi, frame⟩ :=
      freezeStage_framed i base s pc c.wrapper live child rfl
    have run := joinStage front (body.toLinked (images := imageAt base) (tag := .child .freeze))
    have value := freezeFieldValue (c := child) mem result
    have dst : child.cpu.readReg64 .x1 = ((stageAt i).destination).address base s.cpu := by
      simpa only [kind, if_pos rfl] using into
    change fieldAt out (child.cpu.readReg64 .x1) = _ at value
    rw [dst] at value
    have leftArg : child.cpu.readReg64 .x0 = ((stageAt i).argument .x0).address base s.cpu := lo
    rw [leftArg] at value
    refine ⟨⟨out, s.fpcr⟩, ⟨⟨a ++ b, fieldCount front.count (body.count.le.trans ((by decide : Crypto.Ed25519.Freeze.ARM64.program.length ≤ 512).trans (Nat.le_max_left _ _))), run, ⟨pc, a, b, front, kind.symm ▸ FieldTrace.freeze body.toReplay, rfl⟩, rfl, abi, ?_, ?_⟩⟩⟩
    · simpa only [nextFieldMemory, kind, FieldOperation.shared, RISCV64.resultBytes] using value
    · intro p notOutput notScratch
      apply frame p
      intro h
      change (fieldRegion (child.cpu.readReg64 .x1)).Contains p at h
      exact notOutput (dst ▸ h)

  | pow =>
    let child := Pow.prefixInvocation kind live pc c.slots localStage c.powScratch c.pow c.powMulText exponent
    obtain ⟨out, a, b, front, body, bodyCount, result, abi, frame⟩ :=
      Pow.stage_framed i base s pc c.wrapper live child rfl
    have run := joinStage front (liftPow body.toLinked)
    have value := powerFieldValue (c := child) mem result
    have dst : child.cpu.readReg64 .x2 = ((stageAt i).destination).address base s.cpu := by
      simpa only [kind, reduceCtorEq, if_false] using into
    have leftArg : child.cpu.readReg64 .x0 = ((stageAt i).argument .x0).address base s.cpu := lo
    have rightArg : child.cpu.readReg64 .x1 = ((stageAt i).argument .x1).address base s.cpu := hi
    rw [dst, leftArg, rightArg] at value
    refine ⟨⟨out, s.fpcr⟩, ⟨⟨a ++ b, fieldCount front.count (bodyCount.trans (Nat.le_max_right _ _)), run, ⟨pc, a, b, front, kind.symm ▸ FieldTrace.pow child body.toLinked (abi.returns.trans (congrArg (fun n => base + BitVec.ofNat 64 n) (powerResume i kind))), rfl⟩, rfl, abi, ?_, ?_⟩⟩⟩
    · simpa only [nextFieldMemory, kind, FieldOperation.shared, RISCV64.resultBytes] using value
    · intro p notOutput notScratch
      apply frame p
      intro h
      change (Crypto.Ed25519.FePow.ARM64.stackArea child.cpu).Contains p ∨
        (fieldRegion (child.cpu.readReg64 .x2)).Contains p at h
      rcases h with h | h
      · have same : child.cpu.sp = s.cpu.sp := stack
        exact notScratch (.inr ⟨kind, by simpa only [Crypto.Ed25519.FePow.ARM64.stackArea, same] using h⟩)
      · exact notOutput (dst ▸ h)



open Crypto.Ed25519.PointEncode.ARM64 (heldField)

set_option maxRecDepth 16000 in
theorem stageShared :
    ∀ i : Fin 23, let stage := stageAt i; let shared := RISCV64.stageAt i
      stage.operation.shared = shared.call ∧ stage.destination.shared = shared.writeSlot ∧
      (stage.argument .x0).shared = shared.arg 10#5 ∧
      (stage.argument .x1).shared = shared.arg 11#5 := by decide +kernel

theorem literalKnown {offset : Nat} (slot : LiteralSlot offset) :
    RISCV64.SourceSlot ((Argument.literal offset).shared) := by
  rcases slot.1 with rfl | rfl | rfl <;> decide +kernel

structure FieldStore (base : BitVec 64) (s : State) (fields : RISCV64.Fields Encoding) : Prop where
  locals : ∀ off, LocalSlot (.pointer .sp off) → fieldAt s (localField s off).base = fields off
  literals : ∀ off, LiteralSlot off → fieldAt s (literalField base off).base =
    ((Argument.literal off).shared).value RISCV64.fieldOperations fields 0

theorem FieldStore.read {base : BitVec 64} {s : State} {fields : RISCV64.Fields Encoding}
    (store : FieldStore base s fields) (arg : Argument) (slot : PrefixSource arg) :
    fieldAt s (arg.address base s) = arg.shared.value RISCV64.fieldOperations fields 0 := by
  rcases prefixSource_shape slot with stack | ⟨off, rfl, literal⟩
  · obtain ⟨off, rfl, mod, fit⟩ := localSlot_shape stack
    exact store.locals off ⟨mod, fit⟩
  · exact store.literals off literal

private theorem argumentOutsideScratch {base : BitVec 64} {s : State} {i : Fin fieldStages.size}
    (c : PrefixContext base s) {a : Argument} (valid : PrefixSource a) (p : BitVec 64)
    (hit : (fieldRegion (a.address base s)).Contains p) : ¬stageScratch i s p := by
  intro scratch
  rcases scratch with ⟨_, mul⟩ | ⟨_, pow⟩
  · exact c.mulScratch.sourceSeparate c.slots valid p ⟨mul, hit⟩
  · rcases prefixSource_shape valid with localArg | ⟨off, rfl, lit⟩
    · exact c.powScratch.locals p ⟨pow, ((c.slots.localArgument localArg).2.2 p hit).1⟩
    · have powerText : (Crypto.Ed25519.FePow.ARM64.stackArea s).Disjoint (literalField base off) := by
        rcases lit.1 with rfl | rfl | rfl
        · exact c.powScratch.coefficient
        · exact c.powScratch.exponent
        · exact c.powScratch.sqrtMinusOne
      exact powerText p ⟨pow, hit⟩

theorem FieldStore.update {base : BitVec 64} {s out : FramedCPU} {i : Fin fieldStages.size}
    {fields : RISCV64.Fields Encoding}
    (store : FieldStore base s.cpu fields) (c : PrefixContext base s.cpu) (localStage : LocalStage i)
    (run : FieldRun base i s out) :
    FieldStore base out.cpu ((RISCV64.stageAt i).eval RISCV64.fieldOperations fields 0) := by
  let stage := stageAt i
  obtain ⟨dst, lhs, _, rhs⟩ := localStageSlots i localStage
  have shared := stageShared i
  have value : fieldAt out.cpu (stage.destination.address base s.cpu) =
      (RISCV64.stageAt i).fieldResult RISCV64.fieldOperations fields 0 := by
    rw [run.bytes, nextFieldMemory]
    rw [store.read _ lhs, shared.2.2.1, shared.1, ← RISCV64.resultBytes_eval]
    apply RISCV64.resultBytes_congr _ _ _ _ _ rfl
    intro nonfreeze
    have arm : stage.operation ≠ .freeze := by
      intro h
      apply nonfreeze
      rw [← shared.1, show (stageAt i).operation = .freeze from h]
      rfl
    rw [store.read _ (rhs arm).1, shared.2.2.2]
  obtain ⟨offset, shape, _, _⟩ := localSlot_shape dst
  have written : (RISCV64.stageAt i).writeSlot = .stack offset := by
    rw [← shared.2.1, shape]
    rfl
  have keep (a : Argument) (src : PrefixSource a) (different : stage.destination ≠ a) :
      fieldAt out.cpu (a.address base s.cpu) = fieldAt s.cpu (a.address base s.cpu) := by
    apply heldField (region := fieldRegion (a.address base s.cpu)) (c.slots.sourceArgument src).1 rfl
    intro p hit
    exact run.keeps p (fun dest => c.slots.separateArguments dst src different p ⟨dest, hit⟩)
      (argumentOutsideScratch c src p hit)
  constructor
  · intro off valid
    change fieldAt out.cpu (out.cpu.sp + BitVec.ofNat 64 off) = _
    rw [run.abi.stack]
    unfold RISCV64.FieldStage.eval
    rw [written]
    by_cases same : offset = off
    · subst off
      rw [shape] at value
      rw [if_pos (rfl : RISCV64.Argument.stack offset = RISCV64.Argument.stack offset)]
      exact value
    · have different : stage.destination ≠ .pointer .sp off := by
        rw [shape]
        intro eq
        cases eq
        exact same rfl
      rw [if_neg (fun h => same (RISCV64.Argument.stack.inj h))]
      exact (keep (.pointer .sp off) valid different).trans (store.locals off valid)
  · intro off valid
    have different : stage.destination ≠ .literal off := by rw [shape]; intro h; cases h
    exact (keep (.literal off) valid different).trans (store.literals off valid)



theorem PrefixContext.transport {base : BitVec 64} {s start out : State} {events : List InstructionObservation}
    (c : PrefixContext base s) (run : LinkedExecution (imageAt base) start events out)
    (oldMemory : start.mem = s.mem) (sp : out.sp = s.sp) : PrefixContext base out := by
  have localEq : localSlots out = localSlots s := by simp only [localSlots, sp]
  have mulEq : ARM64.mulScratch out = ARM64.mulScratch s := by simp only [ARM64.mulScratch, sp]
  have powEq : Crypto.Ed25519.FePow.ARM64.stackArea out = Crypto.Ed25519.FePow.ARM64.stackArea s := by
    simp only [Crypto.Ed25519.FePow.ARM64.stackArea, sp]
  have reads (p : BitVec 64) (grant : s.mem.canRead p 1 = true) : out.mem.canRead p 1 = true :=
    Crypto.Ed25519.PointDouble.ARM64.keepsRead run p 1 (oldMemory.symm ▸ grant)
  have writes (p : BitVec 64) (grant : s.mem.canWrite p 1 = true) : out.mem.canWrite p 1 = true := by
    rw [← oldMemory] at grant
    unfold Arm64.Memory.canWrite at *
    simp only [allPerm_true_iff] at *
    exact fun j hj => (run.keeps_permissions (p + BitVec.ofNat 64 j)) ▸ grant j hj
  have text {image : Program} {area : Region} (t : ChildText image area s) : ChildText image area out :=
    ⟨run.keeps_code (oldMemory.symm ▸ t.code), t.fits, localEq.symm ▸ t.outsideStack⟩
  exact {
    slots := ⟨localEq.symm ▸ c.slots.stackFits, sp.symm ▸ c.slots.stackAligned,
      fun p h => reads p (c.slots.stackRead p (localEq ▸ h)),
      fun p h => writes p (c.slots.stackWrite p (localEq ▸ h)), c.slots.baseAligned,
      c.slots.literalFits, fun off h p hp => reads p (c.slots.literalRead off h p hp),
      fun off h => localEq.symm ▸ c.slots.stackLiteral off h⟩
    wrapper := run.keeps_code (oldMemory.symm ▸ c.wrapper)
    mul := text c.mul
    add := text c.add
    sub := text c.sub
    freeze := text c.freeze
    pow := text c.pow
    mulScratch := ⟨mulEq.symm ▸ c.mulScratch.extent,
      by rw [localEq, mulEq]; exact c.mulScratch.beforeLocals,
      fun off h => mulEq.symm ▸ c.mulScratch.outsideLiteral off h,
      mulEq.symm ▸ c.mulScratch.outsideCode,
      fun p h => reads p (c.mulScratch.read p (mulEq ▸ h)),
      fun p h => writes p (c.mulScratch.write p (mulEq ▸ h))⟩
    powScratch := ⟨sp.symm ▸ c.powScratch.fits,
      by rw [localEq, powEq]; exact c.powScratch.locals,
      powEq.symm ▸ c.powScratch.wrapper, powEq.symm ▸ c.powScratch.multiplier,
      powEq.symm ▸ c.powScratch.exponent, powEq.symm ▸ c.powScratch.coefficient,
      powEq.symm ▸ c.powScratch.sqrtMinusOne,
      fun p h => reads p (c.powScratch.read p (powEq ▸ h)),
      fun p h => writes p (c.powScratch.write p (powEq ▸ h))⟩ }

theorem PrefixContext.follow {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (c : PrefixContext base s) (run : LinkedExecution (imageAt base) s events out)
    (sp : out.sp = s.sp) : PrefixContext base out :=
  c.transport run rfl sp

def prefixPC (n : Nat) : Nat :=
  if h : n < 18 then (stageAt ⟨n, Nat.lt_trans h (by decide)⟩).startPC else 404

set_option maxRecDepth 16000 in
theorem prefixPC_return :
    ∀ i : Fin 18, let j : Fin fieldStages.size := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
      (stageAt j).callPC + 4 = prefixPC (i.val + 1) := by decide +kernel

open EthLib.Base.ByteOrder (ofLE)
theorem FieldStore.exponent {base : BitVec 64} {s : State} {fields : RISCV64.Fields Encoding}
    (store : FieldStore base s fields) : ofLE (fieldAt s (base + BitVec.ofNat 64 exponentOffset)) < 2^255 := by
  have value := store.literals exponentOffset (by decide)
  change fieldAt s (base + BitVec.ofNat 64 exponentOffset) = exponentBytes at value
  rw [value, exponentBytes, ofLE_bytes PointDecode.exponent (by decide +kernel)]
  decide +kernel

private theorem powerArgument (i : Fin fieldStages.size) (base : BitVec 64) (s : State)
    (pow : (stageAt i).operation = .pow) :
    ((stageAt i).argument .x1).address base s = base + BitVec.ofNat 64 exponentOffset := by
  have literal : ∀ j : Fin fieldStages.size, (stageAt j).operation = .pow →
      (stageAt j).argument .x1 = .literal exponentOffset := by decide +kernel
  rw [literal i pow]
  rfl

inductive PrefixTrace (base : BitVec 64) (start : FramedCPU) :
    Nat → List InstructionObservation → Prop where
  | nil : PrefixTrace base start 0 []
  | next {n : Nat} {s : FramedCPU} {front back : List InstructionObservation} (fit : n < 18)
      (prior : PrefixTrace base start n front)
      (stack : s.cpu.sp = start.cpu.sp)
      (stage : StageTrace base ⟨n, Nat.lt_trans fit (by decide)⟩ s back)
      (exponent : let i : Fin fieldStages.size := ⟨n, Nat.lt_trans fit (by decide)⟩
        (stageAt i).operation = .pow →
          fieldAt (enterField i s.cpu) ((enterField i s.cpu).readReg64 .x1) = exponentBytes) :
      PrefixTrace base start (n + 1) (front ++ back)

theorem PrefixTrace.paired {base : BitVec 64} {s t : FramedCPU} {n : Nat}
    {a b : List InstructionObservation} (first : PrefixTrace base s n a)
    (second : PrefixTrace base t n b) (stack : s.cpu.sp = t.cpu.sp) : a = b := by
  induction first generalizing b with
  | nil => cases second; rfl
  | next fit prior sp stage exponent ih =>
    cases second with
    | next otherFit otherPrior otherSP otherStage otherExponent =>
      rw [ih otherPrior, stage.paired otherStage (sp.trans (stack.trans otherSP.symm))
        (by intro impossible; simp only [Fin.val_mk] at impossible; omega)
        (by intro impossible; simp only [Fin.val_mk] at impossible; omega)
        (fun power => (exponent power).trans (otherExponent power).symm)]

structure PrefixRun (base : BitVec 64) (input out : FramedCPU)
    (initial : RISCV64.Fields Encoding) (n : Nat) (events : List InstructionObservation) : Prop where
  count : events.length ≤ n * (childInstructionBound + 8)
  native : LinkedExecution (imageAt base) input.cpu events out.cpu
  observed : PrefixTrace base input n events
  fpcr : out.fpcr = input.fpcr
  context : PrefixContext base out.cpu
  pc : out.cpu.pc = base + BitVec.ofNat 64 (prefixPC n)
  live : out.cpu.status = .Running
  store : FieldStore base out.cpu (RISCV64.prefixFields initial n)
  sp : out.cpu.sp = input.cpu.sp
  output : out.cpu.readReg64 .x19 = input.cpu.readReg64 .x19
  sign : out.cpu.readReg64 .x20 = input.cpu.readReg64 .x20
  keeps : ∀ p, ¬(localSlots input.cpu).Contains p → ¬(mulScratch input.cpu).Contains p →
    ¬(Crypto.Ed25519.FePow.ARM64.stackArea input.cpu).Contains p → out.cpu.mem.cells p = input.cpu.mem.cells p

theorem runPrefix {base : BitVec 64} {s : FramedCPU} {initial : RISCV64.Fields Encoding}
    (context : PrefixContext base s.cpu) (pc : s.cpu.pc = base + BitVec.ofNat 64 (prefixPC 0))
    (live : s.cpu.status = .Running) (store : FieldStore base s.cpu initial)
    (n : Nat) (bound : n ≤ 18) : ∃ out events, PrefixRun base s out initial n events := by
  induction n with
  | zero => exact ⟨s, [], by simp, .nil _ live, .nil, rfl, context, pc, live, store, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨before, front, ran⟩ := ih (by omega)
    have fit : n < 18 := by omega
    let i : Fin fieldStages.size := ⟨n, Nat.lt_trans fit (by decide)⟩
    have localStage : LocalStage i := .inl (Nat.lt_trans fit (by decide : 18 < 19))
    have entry : before.cpu.pc = base + BitVec.ofNat 64 (stageAt i).startPC := by
      have now := ran.pc
      rw [prefixPC, dif_pos fit] at now
      exact now
    obtain ⟨out, ⟨step⟩⟩ := ran.context.stage localStage ran.live entry ran.store.exponent
    have expBytes : (stageAt i).operation = .pow →
        fieldAt (enterField i before.cpu) ((enterField i before.cpu).readReg64 .x1) = exponentBytes := by
      intro pow
      rw [(stageArgument_bindings i base before.cpu entry).2.1, powerArgument i base before.cpu pow]
      unfold fieldAt
      have memory : (enterField i before.cpu).mem = before.cpu.mem :=
        (fieldStage_arguments_effect i base before.cpu entry).memory
      rw [memory]
      exact ran.store.literals exponentOffset (by decide)
    refine ⟨out, front ++ step.events, ?_, ran.native.append step.native,
      .next fit ran.observed ran.sp step.observed expBytes, step.fpcr.trans ran.fpcr,
      ran.context.follow step.native step.abi.stack, ?_, step.abi.running, ?_, step.abi.stack.trans ran.sp,
      step.abi.output.trans ran.output, step.abi.sign.trans ran.sign, ?_⟩
    · rw [List.length_append, Nat.succ_mul]; exact Nat.add_le_add ran.count step.count
    · exact step.abi.returns.trans (congrArg (fun n => base + BitVec.ofNat 64 n) (prefixPC_return ⟨n, fit⟩))
    · rw [RISCV64.prefixFields_next initial fit]
      exact ran.store.update ran.context localStage step
    · intro p locals mul pow
      apply Eq.trans (step.keeps p ?_ ?_) (ran.keeps p locals mul pow)
      · intro hit
        have dst := (localStageSlots i localStage).1
        exact locals (by simpa only [localSlots, ran.sp] using (ran.context.slots.localArgument dst).2.2 p hit |>.1)
      · intro hit
        rcases hit with ⟨_, h⟩ | ⟨_, h⟩
        · exact mul (by simpa only [mulScratch, ran.sp] using h)
        · exact pow (by simpa only [Crypto.Ed25519.FePow.ARM64.stackArea, ran.sp] using h)



theorem PrefixContext.selectedRoot {base : BitVec 64} {s : FramedCPU}
    (c : PrefixContext base s.cpu) (live : s.cpu.status = .Running)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt rootStage).startPC)
    (offset : Nat) (selected : s.cpu.readReg64 .x21 = s.cpu.sp + BitVec.ofNat 64 offset)
    (which : offset = 32 ∨ offset = 160) :
    ∃ out, ∃ run : FieldRun base rootStage s out,
      fieldAt out.cpu (localField out.cpu 96).base = PointDecode.freeze (fieldAt s.cpu (localField s.cpu offset).base) := by
  let child := selectedRootInvocation live pc c.slots c.freeze offset selected which
  obtain ⟨out, a, b, front, body, result, abi, frame⟩ :=
    freezeStage_framed rootStage base s pc c.wrapper live child rfl
  have run := joinStage front (body.toLinked (images := imageAt base) (tag := .child .freeze))
  have prepared := fieldStage_arguments_effect rootStage base s.cpu pc
  have regs := stageArgument_bindings rootStage base s.cpu pc
  have value := freezeFieldValue (c := child) prepared.memory result
  change fieldAt out ((enterField rootStage s.cpu).readReg64 .x1) =
    PointDecode.freeze (fieldAt s.cpu ((enterField rootStage s.cpu).readReg64 .x0)) at value
  rw [regs.2.1, regs.1] at value
  refine ⟨⟨out, s.fpcr⟩, ⟨a ++ b, fieldCount front.count (body.count.le.trans ((by decide : Crypto.Ed25519.Freeze.ARM64.program.length ≤ 512).trans (Nat.le_max_left _ _))), run, ⟨pc, a, b, front, FieldTrace.freeze body.toReplay, rfl⟩, rfl, abi, value, ?_⟩, ?_⟩
  · intro p notOutput _
    apply frame p
    intro hit
    change (fieldRegion ((enterField rootStage s.cpu).readReg64 .x1)).Contains p at hit
    rw [regs.2.1] at hit
    exact notOutput hit
  · change fieldAt out (out.sp + 96#64) = _
    rw [abi.stack]
    change fieldAt out (s.cpu.sp + 96#64) = PointDecode.freeze (fieldAt s.cpu (s.cpu.sp + BitVec.ofNat 64 offset))
    change fieldAt out (s.cpu.sp + 96#64) = PointDecode.freeze (fieldAt s.cpu (s.cpu.readReg64 .x21)) at value
    simpa only [selected] using value



theorem PrefixContext.outputProduct {base : BitVec 64} {s : FramedCPU}
    (c : PrefixContext base s.cpu) (live : s.cpu.status = .Running)
    (pc : s.cpu.pc = base + BitVec.ofNat 64 (stageAt outputStage).startPC)
    (place : OutputPlacement base s.cpu) :
    ∃ out, ∃ run : FieldRun base outputStage s out,
      fieldAt out.cpu (out.cpu.readReg64 .x19 + 96#64) =
        PointDecode.mul (fieldAt s.cpu (localField s.cpu 96).base) (fieldAt s.cpu (localField s.cpu 0).base) := by
  let child := outputInvocation live pc c.slots c.mulScratch c.mul place
  obtain ⟨out, a, b, front, body, result, abi, frame⟩ :=
    multiplyStage_framed outputStage base s pc c.wrapper live child rfl
  have run := joinStage front (body.toLinked (images := imageAt base) (tag := .child .mul))
  have prepared := fieldStage_arguments_effect outputStage base s.cpu pc
  have regs := stageArgument_bindings outputStage base s.cpu pc
  have value := multiplyFieldValue (c := child) prepared.memory result
  change fieldAt out ((enterField outputStage s.cpu).readReg64 .x2) =
    PointDecode.mul (fieldAt s.cpu ((enterField outputStage s.cpu).readReg64 .x0))
      (fieldAt s.cpu ((enterField outputStage s.cpu).readReg64 .x1)) at value
  rw [regs.2.2 (by decide), regs.1, regs.2.1] at value
  refine ⟨⟨out, s.fpcr⟩, ⟨a ++ b, fieldCount front.count (body.count.le.trans ((by decide : Crypto.Ed25519.FeMul.ARM64.program.length ≤ 512).trans (Nat.le_max_left _ _))), run, ⟨pc, a, b, front, FieldTrace.mul body.toReplay, rfl⟩, rfl, abi, value, ?_⟩, ?_⟩
  · intro p notOutput notScratch
    apply frame p
    intro hit
    change (fieldRegion ((enterField outputStage s.cpu).readReg64 .x2)).Contains p ∨
      (⟨(enterField outputStage s.cpu).sp - 64#64, 64⟩ : Region).Contains p at hit
    rcases hit with dst | scratch
    · rw [regs.2.2 (by decide)] at dst
      exact notOutput dst
    · rw [show (enterField outputStage s.cpu).sp = s.cpu.sp from prepared.stack] at scratch
      exact notScratch (.inl ⟨rfl, scratch⟩)
  · change fieldAt out (out.readReg64 .x19 + 96#64) = _
    rw [abi.output]
    exact value


end Crypto.Ed25519.PointDecode.ARM64
