import Proofs.Ed25519PublicKey.ARM64ReboundMulFinish

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

def rootEncodeSite (s : Arm64.State) := runDecoded publicKeyEncodeArgs s
def rootEncodeEntry (s : Arm64.State) := linkedBranch (rootEncodeSite s) (3792#64 - 72#64)

private theorem rootEncodeArgs (s : Arm64.State) :
    (rootEncodeEntry s).readReg64 .x0 = s.readReg64 .x19 ∧
      (rootEncodeEntry s).readReg64 .x1 = s.sp + 64#64 ∧
      (rootEncodeEntry s).sp = s.sp ∧ (rootEncodeEntry s).mem = s.mem := by
  simp (config := {decide := true}) [rootEncodeEntry, rootEncodeSite, publicKeyEncodeArgs,
    linkedBranch, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add]

private theorem encodeArgsControl (s : Arm64.State) :
    (runDecoded publicKeyEncodeArgs s).pc = s.pc + 8#64 ∧
      (runDecoded publicKeyEncodeArgs s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 = s.pc + 8#64
  rw [BitVec.add_assoc]
  rfl

private theorem pointPointer (root : Word) : root - 288#64 + 64#64 = root - 224#64 := by
  rw [show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

structure RootEncodeStart (base : Word) (s multiplied : Arm64.State) : Prop where
  pc : (rootEncodeEntry multiplied).pc = base + 3792#64
  live : (rootEncodeEntry multiplied).status = .Running
  stack : (rootEncodeEntry multiplied).sp = s.sp - 288#64
  source : (rootEncodeEntry multiplied).readReg64 .x1 = s.sp - 224#64
  destination : (rootEncodeEntry multiplied).readReg64 .x0 = multiplied.readReg64 .x19
  link : (rootEncodeEntry multiplied).readReg64 .lr = base + 76#64
  memory : (rootEncodeEntry multiplied).mem = multiplied.mem
  path : LinkedPath s (rootEncodeEntry multiplied)

set_option maxRecDepth 8192 in
private theorem encodeArrival {base : Word} {s prior : Arm64.State}
    (pc : prior.pc = base + 64#64) (text : (publicKeyProgram base).CodeLoaded prior.mem)
    (alive : prior.status = .Running) (priorSP : prior.sp = s.sp - 288#64)
    (path : LinkedPath s prior) : RootEncodeStart base s prior := by
  let site := rootEncodeSite prior
  have args := encodeArgsControl prior
  have sitePC : site.pc = base + 72#64 := by
    rw [show site.pc = _ from args.1, pc, BitVec.add_assoc]
    rfl
  have siteLive := args.2.trans alive
  obtain ⟨_, argReplay⟩ := fragment_replay publicKey_decodes.2.2.2.2.2.1 pc text alive
  have prepared := LinkedReplay.from argReplay (localLinked (checkStraightLine_permitted publicKey_decodes.2.2.2.2.2.1))
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base site 72 (3792#64 - 72#64)
    (by decide) publicKey_decodes.2.2.2.2.2.2.1 sitePC (prepared.keepsCode text) siteLive
  have view := linkedBranch_effect site (3792#64 - 72#64)
  have entryPC : (rootEncodeEntry prior).pc = base + 3792#64 :=
    view.target.trans ((congrArg (· + (3792#64 - 72#64)) sitePC).trans (BitVec.add_assoc _ _ _))
  have returnPC : (rootEncodeEntry prior).readReg64 .lr = base + 76#64 :=
    view.link.trans ((congrArg (· + 4#64) sitePC).trans (BitVec.add_assoc _ _ _))
  have allowed : [Arm64.Instr.bl (3792#64 - 72#64)].all linkedInstruction = true := by decide +kernel
  have passed := rootEncodeArgs prior
  have sp := priorSP
  have ptr := passed.2.1.trans ((congrArg (· + 64#64) sp).trans (pointPointer s.sp))
  exact ⟨entryPC, view.status.trans siteLive, passed.2.2.1.trans sp, ptr, passed.1, returnPC,
    passed.2.2.2, path.trans
      ⟨_, prepared.append (LinkedReplay.from branch allowed)⟩⟩


theorem root_toEncode {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (entry : RootOpenMemory base s) (point : PointStart base s expanded seed)
    (finished : ReboundMulFinish base s expanded) :
    RootEncodeStart base s (mulReturned (rootMultiplyEntry expanded)) := by
  let prior := mulReturned (rootMultiplyEntry expanded)
  obtain ⟨events, ran⟩ := finished.path
  have text := ran.keepsCode entry.image
  have pc := finished.abi.returns.trans point.returnPC
  have alive := finished.abi.status.trans point.live
  have sp := finished.abi.stack.trans point.stack
  exact @encodeArrival base s prior pc text alive sp ⟨events, ran⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
