import Proofs.Ed25519PublicKey.ARM64CallerEncodeEntry
import Proofs.Ed25519PublicKey.ARM64CallerPowerSeed

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)

structure CallerEncodePowerEntry (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  encoderFrame : SnapshotFrameGrant (publicKeyEncodeEntry windows s)
  encoderLive : (encSaved (publicKeyEncodeEntry windows s)).status = .Running
  link : EncodeCall 52 976#64 encodePowerArgs (base + 3760#64) (encSaved (publicKeyEncodeEntry windows s))
  entryPC : (encPowerEntry (publicKeyEncodeEntry windows s)).pc = base + 3760#64 + 976#64
  live : (encPowerEntry (publicKeyEncodeEntry windows s)).status = .Running
  entryStack : (encPowerEntry (publicKeyEncodeEntry windows s)).sp = s.sp - 480#64
  inputAddress : (encPowerEntry (publicKeyEncodeEntry windows s)).readReg64 .x0 = s.sp - 160#64
  outputAddress : (encPowerEntry (publicKeyEncodeEntry windows s)).readReg64 .x2 = s.sp - 480#64
  returnPC : (encPowerEntry (publicKeyEncodeEntry windows s)).readReg64 .lr = base + 3760#64 + 56#64
  exponent : (encPowerEntry (publicKeyEncodeEntry windows s)).readReg64 .x1 = base + 5832#64
  seedFrame : SnapshotFrameGrant (encPowerEntry (publicKeyEncodeEntry windows s))
  seed : PowerSeedAccess (powerSaved (encPowerEntry (publicKeyEncodeEntry windows s)))
  rights : PointStackGrants s.sp (encPowerEntry (publicKeyEncodeEntry windows s))
  path : LinkedPath s (encPowerEntry (publicKeyEncodeEntry windows s))

private theorem encoderSaveCursor (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (encSaved s).pc = s.pc + 32#64 ∧ (encSaved s).status = s.status := by
  unfold encSaved encodeSave
  rw [enter_caller s 96#12 frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, rfl⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  rw [BitVec.add_assoc]
  rfl

private theorem encoderPowerCallCursor (s : Arm64.State) :
    (runDecoded encodePowerArgs s).pc = s.pc + 20#64 ∧ (runDecoded encodePowerArgs s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 20#64
  simp only [BitVec.add_assoc]
  rfl

private theorem rootPointRights {windows base s} (call : PublicKeyEntryCall windows base s) : PointStackGrants s.sp s := by
  intro off fits
  have rights := publicKey_stackGrants windows s call.available call.read call.stable call.write off 8 fits
  cases windows <;> exact rights

set_option maxRecDepth 8192 in
theorem publicKey_powerEntryFromEncoder {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (encode : CallerEncodeEntry windows base s)
    (text : (encodeProgram (base + 3760#64)).CodeLoaded s.mem) : CallerEncodePowerEntry windows base s := by
  let enc := publicKeyEncodeEntry windows s
  let pw := encPowerEntry enc
  let eb := base + 3760#64
  have align := beq_iff_eq.mp call.aligned
  have fromRoot := rootPointRights call
  have encodedRights := fromRoot.transport encode.path
  have frame := (snapshotFrame_fromStack 288 call.available align (by decide) (by decide) encode.entrySP encodedRights).1
  have saved := encoderSaveCursor enc frame
  have savedPC := saved.1.trans (congrArg (· + 32#64) encode.entryPC)
  have savedLive := saved.2.trans encode.entryLive
  obtain ⟨_, enterRun⟩ := encode.path
  have opened : EncodePath eb enc (encSaved enc) :=
    EncodePath.fragment encode_decodes.1 (by simpa using encode.entryPC) (enterRun.keepsCode text) savedLive
  have setup := encoderPowerCallCursor (encSaved enc)
  have sitePC : (runDecoded encodePowerArgs (encSaved enc)).pc = eb + 52#64 := by
    rw [setup.1, savedPC, BitVec.add_assoc]
    rfl
  have layout : EncodeCall 52 976#64 encodePowerArgs eb (encSaved enc) :=
    ⟨savedPC, opened.keepCode (enterRun.keepsCode text), sitePC, setup.2.trans savedLive⟩
  have jump := encodeLinked_replays 52 976#64 encodePowerArgs eb (encSaved enc)
    layout (by decide) encode_decodes.2.1 encode_decodes.2.2.1
  have forms : [Arm64.Instr.bl (976#64 - 52#64)].all linkedInstruction = true := by decide +kernel
  have path : LinkedPath s pw :=
    encode.path.trans (opened.linked.trans (jump.prepare.linked.trans (LinkedPath.from jump.entry forms)))
  have beginStack : pw.sp = s.sp - 480#64 := by
    rw [show pw.sp = _ from encoderPowerEntry_stack enc frame, encode.entrySP, BitVec.sub_sub]
    rfl
  have arguments := encPowerEntry_arguments enc frame
  have input : pw.readReg64 .x0 = s.sp - 160#64 := by
    rw [show pw.readReg64 .x0 = _ from arguments.2.1, encode.pointPtr, show 224#64 = 160#64 + 64#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have index : pw.readReg64 .x1 = base + 5832#64 := by
    rw [show pw.readReg64 .x1 = _ from arguments.2.2.1, encode.entryPC, BitVec.add_assoc]
    rfl
  have link : pw.readReg64 .lr = eb + 56#64 := by
    rw [show pw.readReg64 .lr = _ from (linkedBranch_effect (runDecoded encodePowerArgs (encSaved enc)) _).link,
      sitePC, BitVec.add_assoc]
    rfl
  have rights := fromRoot.transport path
  have powFrame := (snapshotFrame_fromStack 480 call.available align (by decide) (by decide) beginStack rights).1
  have seed := (powerSeed_fromCallerStack powFrame call.available align beginStack input rights).1
  exact ⟨frame, savedLive, layout, jump.pc, jump.live, beginStack, input, arguments.1.trans beginStack, link, index, powFrame, seed, rights, path⟩

end Crypto.Ed25519.PublicKey.ARM64
