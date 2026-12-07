import Proofs.Ed25519PublicKey.ARM64ReboundRootOpen

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word hashSeed)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add instructionObservation)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Baseline (Authority)
open Crypto.Ed25519.PublicKey (prunedBytes)

theorem pointArguments (s : Arm64.State) :
    let out := rootMultiplyEntry s
    out.readReg64 .x0 = s.sp + 64#64 ∧ out.readReg64 .x1 = s.sp ∧ out.readReg64 .x2 = s.pc + 6112#64 ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [rootMultiplyEntry, rootMultiplySite, publicKeyMultiplyArgs,
    linkedBranch, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

private theorem pointArgumentsControl (s : Arm64.State) :
    (rootMultiplySite s).pc = s.pc + 12#64 ∧ (rootMultiplySite s).status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 + 4#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rfl

structure PointStart (base : Word) (s expanded : Arm64.State) (seed : Vector UInt8 32) : Prop where
  pc : (rootMultiplyEntry expanded).pc = base + 2384#64
  returnPC : (rootMultiplyEntry expanded).readReg64 .lr = base + 64#64
  stack : (rootMultiplyEntry expanded).sp = s.sp - 288#64
  live : (rootMultiplyEntry expanded).status = .Running
  output : (rootMultiplyEntry expanded).readReg64 .x0 = s.sp - 288#64 + 64#64
  scalarAddress : (rootMultiplyEntry expanded).readReg64 .x1 = s.sp - 288#64
  destination : (rootMultiplyEntry expanded).readReg64 .x19 = s.readReg64 .x1
  basePoint : (rootMultiplyEntry expanded).readReg64 .x2 = base + 6160#64
  scalar : ∀ i : Fin 32, (rootMultiplyEntry expanded).mem.read8
    ((rootMultiplyEntry expanded).readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (prunedBytes (hashSeed seed))[i.val].toBitVec
  path : LinkedPath s (rootMultiplyEntry expanded)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem root_toPoint {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (entry : RootOpenMemory base s)
    (expansion : ExpandResult (rootExpandEntry s) expanded seed) : PointStart base s expanded seed := by
  have opened := root_open entry
  obtain ⟨_, front⟩ := opened.path.trans expansion.native
  have donePC := expansion.returns.trans opened.link
  have doneText := front.keepsCode entry.image
  have sp := expansion.stack.trans opened.stack
  have control := pointArgumentsControl expanded
  have pc := control.1.trans ((congrArg (· + 12#64) donePC).trans (BitVec.add_assoc _ _ _))
  have live := control.2.trans expansion.live
  obtain ⟨_, setup⟩ := fragment_replay publicKey_decodes.2.2.2.1 donePC doneText live
  have args := LinkedReplay.from setup (localLinked (checkStraightLine_permitted publicKey_decodes.2.2.2.1))
  have jumped := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base (rootMultiplySite expanded)
    60 (2384#64 - 60#64) (by decide) publicKey_decodes.2.2.2.2.1 pc (args.keepsCode doneText) live
  have forms : [Arm64.Instr.bl (2384#64 - 60#64)].all linkedInstruction = true := by decide +kernel
  have branch := linkedBranch_effect (rootMultiplySite expanded) (2384#64 - 60#64)
  have shape := pointArguments expanded
  refine ⟨branch.target.trans ((congrArg (· + (2384#64 - 60#64)) pc).trans (BitVec.add_assoc _ _ _)),
    branch.link.trans ((congrArg (· + 4#64) pc).trans (BitVec.add_assoc _ _ _)),
    shape.2.2.2.2.1.trans sp, branch.status.trans live, shape.1.trans (congrArg (· + 64#64) sp),
    shape.2.1.trans sp,
    shape.2.2.2.1.trans ((expansion.registers ⟨2, by decide⟩).trans (rootExpand_destination s entry.frame)),
    shape.2.2.1.trans ((congrArg (· + 6112#64) donePC).trans (BitVec.add_assoc _ _ _)), ?_,
    ⟨_, (front.append args).append (LinkedReplay.from jumped forms)⟩⟩
  intro i
  have src := shape.2.1.trans (sp.trans opened.target.symm)
  exact (congrArg (fun m : Arm64.Memory => m.read8 ((rootMultiplyEntry expanded).readReg64 .x1 + BitVec.ofNat 64 i.val))
    shape.2.2.2.2.2).trans
      ((congrArg (fun p : Word => expanded.mem.read8 (p + BitVec.ofNat 64 i.val)) src).trans (expansion.scalar i))

private theorem pointArgsObserved {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents publicKeyMultiplyArgs s = decodedEvents publicKeyMultiplyArgs t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) = _
  rw [pc, sp]
  rfl

private theorem replaceTraceEvents {s t : Arm64.State} {es fs : List InstructionObservation}
    (same : es = fs) (path : LinkedReplay s es t) : LinkedReplay s fs t :=
  Eq.mp (congrArg (fun ev : List InstructionObservation => LinkedReplay s ev t) same) path

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem pointHandoff_uniform {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 48#64) (pcT : t.pc = base + 48#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem) :
    ∃ es, LinkedReplay s es (rootMultiplyEntry s) ∧ LinkedReplay t es (rootMultiplyEntry t) ∧ es.length = 4 := by
  let delta : Word := 2384#64 - 60#64
  have args (v : Arm64.State) (pc : v.pc = base + 48#64) (alive : v.status = .Running) :
      (rootMultiplySite v).pc = base + 60#64 ∧ (rootMultiplySite v).status = .Running :=
    let control := pointArgumentsControl v
    ⟨control.1.trans ((congrArg (· + 12#64) pc).trans (BitVec.add_assoc _ _ _)), control.2.trans alive⟩
  obtain ⟨es, a⟩ := fragment_replay publicKey_decodes.2.2.2.1 pcS textS (args s pcS liveS).2
  obtain ⟨_, b⟩ := fragment_replay publicKey_decodes.2.2.2.1 pcT textT (args t pcT liveT).2
  have observed := a.decoded_events.trans ((pointArgsObserved (pcS.trans pcT.symm) sp).trans b.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted publicKey_decodes.2.2.2.1)
  have frontA := LinkedReplay.from a forms
  have frontB := replaceTraceEvents observed.symm (LinkedReplay.from b forms)
  have nextA := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base (rootMultiplySite s) 60 delta
    (by decide) publicKey_decodes.2.2.2.2.1 (args s pcS liveS).1 (frontA.keepsCode textS) (args s pcS liveS).2
  have nextB := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base (rootMultiplySite t) 60 delta
    (by decide) publicKey_decodes.2.2.2.2.1 (args t pcT liveT).1 (frontB.keepsCode textT) (args t pcT liveT).2
  have samePC := (args s pcS liveS).1.trans (args t pcT liveT).1.symm
  have sameSP : (rootMultiplySite s).sp = (rootMultiplySite t).sp := sp
  have common : instructionObservation (.bl delta) (rootMultiplySite s) =
      instructionObservation (.bl delta) (rootMultiplySite t) := by
    change (⟨(rootMultiplySite s).pc, (rootMultiplySite s).pc + delta, (rootMultiplySite s).sp,
      (rootMultiplySite s).sp, []⟩ : InstructionObservation) =
      ⟨(rootMultiplySite t).pc, (rootMultiplySite t).pc + delta, (rootMultiplySite t).sp, (rootMultiplySite t).sp, []⟩
    rw [samePC, sameSP]
  have one : [Arm64.Instr.bl delta].all linkedInstruction = true := rfl
  refine ⟨es ++ [_], frontA.append (LinkedReplay.from nextA one),
    frontB.append (replaceTraceEvents (congrArg (fun x => [x]) common).symm (LinkedReplay.from nextB one)), ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, a.decoded_events, decodedEvents_length]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem root_throughPointCallUniform {windows : Bool} {base : Word} {s t : Arm64.State}
    {seedA seedB : Vector UInt8 32} {authA authB : Authority}
    (a : RootOpenMemory base s) (b : RootOpenMemory base t)
    (expandA : PhysicalExpandCall windows (base + 832#64) s.sp (rootExpandEntry s) seedA authA)
    (expandB : PhysicalExpandCall windows (base + 832#64) s.sp (rootExpandEntry t) seedB authB)
    (sp : s.sp = t.sp) (seedAddress : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ es outA outB,
      LinkedReplay s es (rootMultiplyEntry outA) ∧ LinkedReplay t es (rootMultiplyEntry outB) ∧
      PointStart base s outA seedA ∧ PointStart base t outB seedB ∧
      KeepsRootSave s.sp (rootExpandEntry s) outA ∧ KeepsRootSave t.sp (rootExpandEntry t) outB ∧ es.length ≤ 35409 := by
  have stateA := root_open a
  have stateB := root_open b
  have source := stateA.source.trans (seedAddress.trans stateB.source.symm)
  obtain ⟨_, frontA, frontB, startBound⟩ := root_open_uniform a b sp
  obtain ⟨_, expandedA, expandedB, middleA, middleB, resultA, resultB, savedA, savedB, expandBound⟩ :=
    expand_uniformPhysical expandA expandB source (stateA.link.trans stateB.link.symm)
  have entryA := root_toPoint a resultA
  have entryB := root_toPoint b resultB
  have bothA := frontA.append middleA
  have bothB := frontB.append middleB
  have sameSP := (resultA.stack.trans stateA.stack).trans
    ((congrArg (· - 288#64) sp).trans (resultB.stack.trans stateB.stack).symm)
  obtain ⟨_, endA, endB, bound⟩ := pointHandoff_uniform
    (resultA.returns.trans stateA.link) (resultB.returns.trans stateB.link)
    resultA.live resultB.live sameSP (bothA.keepsCode a.image) (bothB.keepsCode b.image)
  exact ⟨_, _, _, bothA.append endA, bothB.append endB, entryA, entryB, savedA, sp ▸ savedB, by
    simp only [List.length_append, bound]; omega⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
