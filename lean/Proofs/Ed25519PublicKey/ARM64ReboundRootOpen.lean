import Proofs.Ed25519PublicKey.ARM64ReboundExpandUniform
import Proofs.Ed25519PublicKey.ARM64PublicKeyImages
import Proofs.Ed25519PublicKey.ARM64LinkedBranch
import Proofs.Ed25519PublicKey.ARM64CallerStackTrace

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded instructionObservation addWithCarry64_add InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted enter_caller)

abbrev rootSaved (s : Arm64.State) := runDecoded publicKeySave s
abbrev rootExpandSite (s : Arm64.State) := runDecoded publicKeyExpandArgs (rootSaved s)
abbrev rootExpandEntry (s : Arm64.State) := linkedBranch (rootExpandSite s) (832#64 - 44#64)
def rootMultiplySite (s : Arm64.State) := runDecoded publicKeyMultiplyArgs s
def rootMultiplyEntry (s : Arm64.State) := linkedBranch (rootMultiplySite s) (2384#64 - 60#64)

structure RootOpenMemory (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  image : (publicKeyProgram base).CodeLoaded s.mem
  frame : SnapshotFrameGrant s

structure RootExpandEntered (base : Word) (s : Arm64.State) : Prop where
  pc : (rootExpandEntry s).pc = base + 832#64
  link : (rootExpandEntry s).readReg64 .lr = base + 48#64
  stack : (rootExpandEntry s).sp = s.sp - 288#64
  live : (rootExpandEntry s).status = .Running
  source : (rootExpandEntry s).readReg64 .x1 = s.readReg64 .x0
  target : (rootExpandEntry s).readReg64 .x0 = s.sp - 288#64
  path : LinkedPath s (rootExpandEntry s)

private theorem expandArgs_effect (s : Arm64.State) :
    let out := linkedBranch (runDecoded publicKeyExpandArgs s) (832#64 - 44#64)
    out.readReg64 .x19 = s.readReg64 .x1 ∧ out.readReg64 .x0 = s.sp ∧
      out.readReg64 .x1 = s.readReg64 .x0 ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [publicKeyExpandArgs, linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add]

theorem rootExpand_memory (s : Arm64.State) : (rootExpandEntry s).mem = (rootSaved s).mem :=
  (expandArgs_effect (rootSaved s)).2.2.2.2

theorem rootExpand_destination (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (rootExpandEntry s).readReg64 .x19 = s.readReg64 .x1 := by
  apply ((expandArgs_effect (rootSaved s)).1).trans
  unfold rootSaved publicKeySave
  rw [enter_caller s 192#12 frame.aligned frame.frameAligned frame.write]
  rfl

private theorem rootArgsControl (s : Arm64.State) :
    let out := runDecoded publicKeyExpandArgs s
    out.pc = s.pc + 12#64 ∧ out.status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 + 4#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rfl

private theorem rootSaveControl (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    let next := rootSaved s
    next.pc = s.pc + 32#64 ∧ next.sp = s.sp - 288#64 ∧ next.status = s.status ∧
      next.readReg64 .x0 = s.readReg64 .x0 := by
  unfold rootSaved publicKeySave
  rw [enter_caller s 192#12 frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, ?_, rfl, rfl⟩
  · change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]; rfl
  · change s.sp - 96#64 - 192#64 = _
    rw [BitVec.sub_sub]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem root_open {base : Word} {s : Arm64.State} (entry : RootOpenMemory base s) : RootExpandEntered base s := by
  let saved := rootSaved s
  let site := rootExpandSite s
  have a := rootSaveControl s entry.frame
  have b := rootArgsControl saved
  have savePC := a.1.trans (congrArg (· + 32#64) entry.pc)
  have savedLive := a.2.2.1.trans entry.live
  have sitePC := b.1.trans ((congrArg (· + 12#64) savePC).trans (BitVec.add_assoc _ _ _))
  have siteLive := b.2.trans savedLive
  have pos : s.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using entry.pc
  obtain ⟨_, first⟩ := fragment_replay publicKey_decodes.1 pos entry.image savedLive
  have saveForms := localLinked (checkStraightLine_permitted publicKey_decodes.1)
  have head := LinkedReplay.from first saveForms
  obtain ⟨_, args⟩ := fragment_replay publicKey_decodes.2.1 savePC (head.keepsCode entry.image) siteLive
  have argsForms := localLinked (checkStraightLine_permitted publicKey_decodes.2.1)
  have setup := head.append (LinkedReplay.from args argsForms)
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base site 44 (832#64 - 44#64)
    (by decide) publicKey_decodes.2.2.1 sitePC (setup.keepsCode entry.image) siteLive
  have forms : [Arm64.Instr.bl (832#64 - 44#64)].all linkedInstruction = true := by decide +kernel
  have call := linkedBranch_effect site (832#64 - 44#64)
  have pc : (rootExpandEntry s).pc = base + 832#64 :=
    call.target.trans ((congrArg (· + (832#64 - 44#64)) sitePC).trans (BitVec.add_assoc _ _ _))
  have link : (rootExpandEntry s).readReg64 .lr = base + 48#64 :=
    call.link.trans ((congrArg (· + 4#64) sitePC).trans (BitVec.add_assoc _ _ _))
  have registers := expandArgs_effect saved
  exact ⟨pc, link, registers.2.2.2.1.trans a.2.1,
    call.status.trans siteLive,
    registers.2.2.1.trans a.2.2.2,
    registers.2.1.trans a.2.1,
    ⟨_, setup.append (LinkedReplay.from branch forms)⟩⟩

private theorem rootArgsObservations {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents publicKeyExpandArgs s = decodedEvents publicKeyExpandArgs t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] :
    List Crypto.ARM64.Imported.InstructionObservation) = _
  rw [pc, sp]
  rfl

private theorem rootBranchObservation (delta : Word) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl delta) s = instructionObservation (.bl delta) t := by
  change (⟨s.pc, s.pc + delta, s.sp, s.sp, []⟩ : Crypto.ARM64.Imported.InstructionObservation) =
    ⟨t.pc, t.pc + delta, t.sp, t.sp, []⟩
  rw [pc, sp]

private theorem relabelEvents {s t : Arm64.State} {first next : List InstructionObservation}
    (eq : first = next) (path : LinkedReplay s first t) : LinkedReplay s next t :=
  Eq.mp (congrArg (fun es : List InstructionObservation => LinkedReplay s es t) eq) path

private theorem openingSavedView {base : Word} {s : Arm64.State} (a : RootOpenMemory base s) :
    (rootSaved s).pc = base + 32#64 ∧ (rootSaved s).status = .Running :=
  let h := rootSaveControl s a.frame
  ⟨h.1.trans (congrArg (· + 32#64) a.pc), h.2.2.1.trans a.live⟩

private theorem openingSiteView {base : Word} {s : Arm64.State} (a : RootOpenMemory base s) :
    (rootExpandSite s).pc = base + 44#64 ∧ (rootExpandSite s).status = .Running :=
  let control := rootArgsControl (rootSaved s)
  let saved := openingSavedView a
  ⟨control.1.trans ((congrArg (· + 12#64) saved.1).trans (BitVec.add_assoc _ _ _)), control.2.trans saved.2⟩

private theorem savedMatch {base : Word} {s t : Arm64.State} (a : RootOpenMemory base s) (b : RootOpenMemory base t)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (rootSaved s) ∧ LinkedReplay t es (rootSaved t) ∧ es.length = 8 := by
  have at0 (q : Arm64.State) (h : RootOpenMemory base q) : q.pc = base + BitVec.ofNat 64 0 := by
    simpa only [BitVec.add_zero] using h.pc
  obtain ⟨es, sa⟩ := fragment_replay publicKey_decodes.1 (at0 s a) a.image (openingSavedView a).2
  obtain ⟨_, sb⟩ := fragment_replay publicKey_decodes.1 (at0 t b) b.image (openingSavedView b).2
  have matchSave := callerEnter_tracePublic 192 (a.pc.trans b.pc.symm) sp
    a.frame.aligned b.frame.aligned a.frame.frameAligned b.frame.frameAligned a.frame.write b.frame.write
  have sameSave := sa.decoded_events.trans (matchSave.trans sb.decoded_events.symm)
  have known := localLinked (checkStraightLine_permitted publicKey_decodes.1)
  exact ⟨es, LinkedReplay.from sa known, relabelEvents sameSave.symm (LinkedReplay.from sb known),
    by rw [sa.decoded_events, decodedEvents_length]; rfl⟩

private theorem rootArgsMatch {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 32#64) (pcT : t.pc = base + 32#64)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded publicKeyExpandArgs s).status = .Running)
    (liveT : (runDecoded publicKeyExpandArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded publicKeyExpandArgs s) ∧
      LinkedReplay t es (runDecoded publicKeyExpandArgs t) ∧ es.length = 3 := by
  obtain ⟨es, aa⟩ := fragment_replay publicKey_decodes.2.1 pcS textS liveS
  obtain ⟨_, ab⟩ := fragment_replay publicKey_decodes.2.1 pcT textT liveT
  have matching := rootArgsObservations (pcS.trans pcT.symm) sp
  have sameArgs := aa.decoded_events.trans (matching.trans ab.decoded_events.symm)
  have formed := localLinked (checkStraightLine_permitted publicKey_decodes.2.1)
  exact ⟨es, LinkedReplay.from aa formed, relabelEvents sameArgs.symm (LinkedReplay.from ab formed),
    by rw [aa.decoded_events, decodedEvents_length]; rfl⟩

private theorem rootCallMatch {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 44#64) (pcT : t.pc = base + 44#64)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (linkedBranch s (832#64 - 44#64)) ∧
      LinkedReplay t es (linkedBranch t (832#64 - 44#64)) ∧ es.length = 1 := by
  let delta : Word := 832#64 - 44#64
  have branchA := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base s
    44 delta (by decide) publicKey_decodes.2.2.1 pcS textS liveS
  have branchB := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base t
    44 delta (by decide) publicKey_decodes.2.2.1 pcT textT liveT
  have common := rootBranchObservation delta (pcS.trans pcT.symm) sp
  have sameBranch := congrArg (fun x => [x]) common
  have one : [Arm64.Instr.bl delta].all linkedInstruction = true := rfl
  exact ⟨_, LinkedReplay.from branchA one, relabelEvents sameBranch.symm (LinkedReplay.from branchB one), rfl⟩

private theorem joinRootOpening (s a b out : Arm64.State) (t u v fin : Arm64.State)
    {save args call : List InstructionObservation}
    (a1 : LinkedReplay s save a) (b1 : LinkedReplay t save u)
    (a2 : LinkedReplay a args b) (b2 : LinkedReplay u args v)
    (a3 : LinkedReplay b call out) (b3 : LinkedReplay v call fin)
    (n : save.length = 8) (m : args.length = 3) (k : call.length = 1) :
    ∃ es, LinkedReplay s es out ∧ LinkedReplay t es fin ∧ es.length ≤ 12 :=
  ⟨_, (a1.append a2).append a3, (b1.append b2).append b3, by
    simp only [List.length_append, n, m, k]; decide⟩

private theorem openingArgsFromSaved {base : Word} {s t : Arm64.State}
    (a : RootOpenMemory base s) (b : RootOpenMemory base t) (sp : s.sp = t.sp)
    {past : List InstructionObservation} (saveA : LinkedReplay s past (rootSaved s))
    (saveB : LinkedReplay t past (rootSaved t)) :
    ∃ es, LinkedReplay (rootSaved s) es (rootExpandSite s) ∧
      LinkedReplay (rootSaved t) es (rootExpandSite t) ∧ es.length = 3 :=
  rootArgsMatch (openingSavedView a).1 (openingSavedView b).1 (saveA.keepsCode a.image) (saveB.keepsCode b.image)
    (openingSiteView a).2 (openingSiteView b).2 ((rootSaveControl s a.frame).2.1.trans
      ((congrArg (· - 288#64) sp).trans (rootSaveControl t b.frame).2.1.symm))

private theorem rootArgsStack (s : Arm64.State) :
    (runDecoded publicKeyExpandArgs s).sp = s.sp := rfl

private theorem openingSiteStack {base : Word} {s : Arm64.State} (a : RootOpenMemory base s) :
    (rootExpandSite s).sp = s.sp - 288#64 :=
  (rootArgsStack (rootSaved s)).trans (rootSaveControl s a.frame).2.1

private theorem openingCallFromSite {base : Word} {s t : Arm64.State}
    (a : RootOpenMemory base s) (b : RootOpenMemory base t) (sp : s.sp = t.sp)
    {past : List InstructionObservation} (left : LinkedReplay s past (rootExpandSite s))
    (right : LinkedReplay t past (rootExpandSite t)) :
    ∃ es, LinkedReplay (rootExpandSite s) es (rootExpandEntry s) ∧
      LinkedReplay (rootExpandSite t) es (rootExpandEntry t) ∧ es.length = 1 :=
  rootCallMatch (s := rootExpandSite s) (t := rootExpandSite t)
    (openingSiteView a).1 (openingSiteView b).1 (left.keepsCode a.image) (right.keepsCode b.image)
    (openingSiteView a).2 (openingSiteView b).2 ((openingSiteStack a).trans
      ((congrArg (· - 288#64) sp).trans (openingSiteStack b).symm))

set_option maxRecDepth 8192 in
theorem root_open_uniform {base : Word} {s t : Arm64.State} (a : RootOpenMemory base s) (b : RootOpenMemory base t)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (rootExpandEntry s) ∧ LinkedReplay t es (rootExpandEntry t) ∧ es.length ≤ 12 := by
  obtain ⟨_, saveA, saveB, saveSize⟩ := savedMatch a b sp
  obtain ⟨_, argsA, argsB, argsSize⟩ := openingArgsFromSaved a b sp saveA saveB
  obtain ⟨_, callA, callB, callSize⟩ := openingCallFromSite a b sp (saveA.append argsA) (saveB.append argsB)
  exact joinRootOpening s (rootSaved s) (rootExpandSite s) (rootExpandEntry s) t (rootSaved t) (rootExpandSite t)
    (rootExpandEntry t) saveA saveB argsA argsB callA callB saveSize argsSize callSize

end Crypto.Ed25519.PublicKey.ARM64.Rebound
