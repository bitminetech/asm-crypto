import Proofs.Ed25519PublicKey.ARM64CallerMulStart

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.Reference.SHA512Block (Word)

structure CallerEncodeEntry (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  multipliedPC : (publicKeyMultiplied windows s).pc = base + 64#64
  multipliedText : (publicKeyProgram base).CodeLoaded (publicKeyMultiplied windows s).mem
  sitePC : (publicKeyEncodeSite windows s).pc = base + 72#64
  siteLive : (publicKeyEncodeSite windows s).status = .Running
  entryPC : (publicKeyEncodeEntry windows s).pc = base + 3760#64
  entryLive : (publicKeyEncodeEntry windows s).status = .Running
  entrySP : (publicKeyEncodeEntry windows s).sp = s.sp - 288#64
  pointPtr : (publicKeyEncodeEntry windows s).readReg64 .x1 = s.sp - 224#64
  returnAddress : (publicKeyEncodeEntry windows s).readReg64 .lr = base + 76#64
  path : LinkedPath s (publicKeyEncodeEntry windows s)

private theorem encodeArgsControl (s : Arm64.State) :
    (runDecoded publicKeyEncodeArgs s).pc = s.pc + 8#64 ∧
      (runDecoded publicKeyEncodeArgs s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 = s.pc + 8#64
  rw [BitVec.add_assoc]
  rfl

private theorem pointPointer (root : Word) : root - 288#64 + 64#64 = root - 224#64 := by
  rw [show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem publicKey_encodeEntryFromMulABI {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s)
    (entry : CallerPointEntry windows base s)
    (abi : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
      (publicKeyMultiplied windows s))
    (fromRoot : LinkedPath s (publicKeyMultiplied windows s)) :
    CallerEncodeEntry windows base s := by
  let prior := publicKeyMultiplied windows s
  let site := publicKeyEncodeSite windows s
  obtain ⟨events, ran⟩ := fromRoot
  have path : LinkedPath s prior := ⟨events, ran⟩
  have pc := abi.returns.trans entry.returnAddress
  have text := ran.keepsCode call.code
  have alive := abi.status.trans entry.entryLive
  have args := encodeArgsControl prior
  have sitePC : site.pc = base + 72#64 := by
    rw [show site.pc = _ from args.1, pc, BitVec.add_assoc]
    rfl
  have siteLive := args.2.trans alive
  have prepared := PublicKeyPath.fragment publicKey_decodes.2.2.2.2.2.1 pc text siteLive
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base site 72 (3760#64 - 72#64)
    (by decide) publicKey_decodes.2.2.2.2.2.2.1 sitePC (prepared.keepCode text) siteLive
  have view := linkedBranch_effect site (3760#64 - 72#64)
  have entryPC : (publicKeyEncodeEntry windows s).pc = base + 3760#64 := by
    rw [show (publicKeyEncodeEntry windows s).pc = _ from view.target, sitePC, BitVec.add_assoc]
    rfl
  have returnPC : (publicKeyEncodeEntry windows s).readReg64 .lr = base + 76#64 := by
    rw [show (publicKeyEncodeEntry windows s).readReg64 .lr = _ from view.link, sitePC, BitVec.add_assoc]
    rfl
  have allowed : [Arm64.Instr.bl (3760#64 - 72#64)].all linkedInstruction = true := by decide +kernel
  have passed := publicKeyEncode_arguments windows s
  have sp := abi.stack.trans entry.entrySP
  have ptr := passed.2.1.trans ((congrArg (· + 64#64) sp).trans (pointPointer s.sp))
  exact ⟨pc, text, sitePC, siteLive, entryPC, view.status.trans siteLive, passed.2.2.1.trans sp, ptr, returnPC,
    path.trans (prepared.linked.trans (LinkedPath.from branch allowed))⟩

end Crypto.Ed25519.PublicKey.ARM64
