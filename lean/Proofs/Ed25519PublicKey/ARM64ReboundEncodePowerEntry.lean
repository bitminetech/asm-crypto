import Proofs.Ed25519PublicKey.ARM64ReboundRootEncode
import Proofs.Ed25519PublicKey.ARM64CallerPowerSeed
import Proofs.Ed25519PublicKey.ARM64EncodeReplay

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)

private theorem attachEncode {base s t} (native : EncodePath base s t) : LinkedPath s t := by
  obtain ⟨_, _, replay, forms⟩ := native
  exact LinkedPath.from replay (localLinked forms)

structure RootPowerEntry (base : Word) (s multiplied : Arm64.State) : Prop where
  encoderFrame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant (rootEncodeEntry multiplied)
  encoderLive : (encSaved (rootEncodeEntry multiplied)).status = .Running
  link : EncodeCall 52 976#64 encodePowerArgs (base + 3792#64) (encSaved (rootEncodeEntry multiplied))
  entryPC : (encPowerEntry (rootEncodeEntry multiplied)).pc = base + 3792#64 + 976#64
  live : (encPowerEntry (rootEncodeEntry multiplied)).status = .Running
  entryStack : (encPowerEntry (rootEncodeEntry multiplied)).sp = s.sp - 480#64
  inputAddress : (encPowerEntry (rootEncodeEntry multiplied)).readReg64 .x0 = s.sp - 160#64
  outputAddress : (encPowerEntry (rootEncodeEntry multiplied)).readReg64 .x2 = s.sp - 480#64
  returnPC : (encPowerEntry (rootEncodeEntry multiplied)).readReg64 .lr = base + 3792#64 + 56#64
  exponent : (encPowerEntry (rootEncodeEntry multiplied)).readReg64 .x1 = base + 5864#64
  seedFrame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant (encPowerEntry (rootEncodeEntry multiplied))
  seed : PowerSeedAccess (powerSaved (encPowerEntry (rootEncodeEntry multiplied)))
  rights : PointStackGrants s.sp (encPowerEntry (rootEncodeEntry multiplied))
  path : LinkedPath s (encPowerEntry (rootEncodeEntry multiplied))

private theorem encoderSaveCursor (s : Arm64.State) (frame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant s) :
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


set_option maxRecDepth 8192 in
theorem reboundPowerEntry {base : Word} {s multiplied : Arm64.State}
    (encode : RootEncodeStart base s multiplied)
    (available : 1504 ≤ s.sp.toNat) (aligned : s.sp &&& 15#64 = 0#64)
    (stackRights : PointStackGrants s.sp s)
    (text : (encodeProgram (base + 3792#64)).CodeLoaded s.mem) :
    RootPowerEntry base s multiplied := by
  let enc := rootEncodeEntry multiplied
  let pw := encPowerEntry enc
  let eb := base + 3792#64
  have align := aligned
  have fromRoot := stackRights
  have encodedRights := fromRoot.transport encode.path
  have frame := (snapshotFrame_fromStack 288 available align (by decide) (by decide) encode.stack encodedRights).1
  have saved := encoderSaveCursor enc frame
  have savedPC := saved.1.trans (congrArg (· + 32#64) encode.pc)
  have savedLive := saved.2.trans encode.live
  obtain ⟨_, enterRun⟩ := encode.path
  have opened : EncodePath eb enc (encSaved enc) :=
    EncodePath.fragment encode_decodes.1 (by simpa using encode.pc) (enterRun.keepsCode text) savedLive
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
    encode.path.trans ((attachEncode opened).trans ((attachEncode jump.prepare).trans (LinkedPath.from jump.entry forms)))
  have beginStack : pw.sp = s.sp - 480#64 := by
    rw [show pw.sp = _ from encoderPowerEntry_stack enc frame, encode.stack, BitVec.sub_sub]
    rfl
  have arguments := encPowerEntry_arguments enc frame
  have input : pw.readReg64 .x0 = s.sp - 160#64 := by
    rw [show pw.readReg64 .x0 = _ from arguments.2.1, encode.source, show 224#64 = 160#64 + 64#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have index : pw.readReg64 .x1 = base + 5864#64 := by
    rw [show pw.readReg64 .x1 = _ from arguments.2.2.1, encode.pc, BitVec.add_assoc]
    rfl
  have link : pw.readReg64 .lr = eb + 56#64 := by
    rw [show pw.readReg64 .lr = _ from (linkedBranch_effect (runDecoded encodePowerArgs (encSaved enc)) _).link,
      sitePC, BitVec.add_assoc]
    rfl
  have rights := fromRoot.transport path
  have powFrame := (snapshotFrame_fromStack 480 available align (by decide) (by decide) beginStack rights).1
  have seed := (powerSeed_fromCallerStack powFrame available align beginStack input rights).1
  exact ⟨frame, savedLive, layout, jump.pc, jump.live, beginStack, input, arguments.1.trans beginStack, link, index, powFrame, seed, rights, path⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
