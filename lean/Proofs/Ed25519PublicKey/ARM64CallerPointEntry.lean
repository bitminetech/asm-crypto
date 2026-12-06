import Proofs.Ed25519PublicKey.ARM64CallerSHAWrapper
import Proofs.Ed25519PublicKey.ARM64ExpandPublicTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.Reference.SHA512Block (Word)

structure CallerPointEntry (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  expandedPC : (publicKeyExpanded windows s).pc = base + 48#64
  expandedText : (publicKeyProgram base).CodeLoaded (publicKeyExpanded windows s).mem
  sitePC : (publicKeyMultiplySite windows s).pc = base + 60#64
  siteLive : (publicKeyMultiplySite windows s).status = .Running
  entryPC : (publicKeyMultiplyEntry windows s).pc = base + 2384#64
  entryLive : (publicKeyMultiplyEntry windows s).status = .Running
  entrySP : (publicKeyMultiplyEntry windows s).sp = s.sp - 288#64
  returnAddress : (publicKeyMultiplyEntry windows s).readReg64 .lr = base + 64#64
  path : LinkedPath s (publicKeyMultiplyEntry windows s)

private theorem multiplyArgsControl (s : Arm64.State) :
    (runDecoded publicKeyMultiplyArgs s).pc = s.pc + 12#64 ∧
      (runDecoded publicKeyMultiplyArgs s).status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
    rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
    rfl
  · rfl

private theorem multiplyBranchAddresses (base : Word) (site : Arm64.State) (pc : site.pc = base + 60#64) :
    (linkedBranch site (2384#64 - 60#64)).pc = base + 2384#64 ∧
      (linkedBranch site (2384#64 - 60#64)).readReg64 .lr = base + 64#64 := by
  have view := linkedBranch_effect site (2384#64 - 60#64)
  constructor
  · rw [view.target, pc, BitVec.add_assoc]
    rfl
  · rw [view.link, pc, BitVec.add_assoc]
    rfl

private theorem expandBranchLink (base : Word) (s : Arm64.State) (pc : (publicKeyExpandSite s).pc = base + 44#64) :
    (publicKeyExpandEntry s).readReg64 .lr = base + 48#64 := by
  rw [show (publicKeyExpandEntry s).readReg64 .lr = _ from (linkedBranch_effect (publicKeyExpandSite s) (832#64 - 44#64)).link,
    pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem publicKey_pointEntryFromExpansion {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s)
    (expandText : (expandProgram windows (base + 832#64)).CodeLoaded s.mem)
    (expand : ExpandTraceInvocation windows (base + 832#64) (publicKeyExpandEntry s)) :
    CallerPointEntry windows base s := by
  let entry := publicKeyExpandEntry s
  let expanded := publicKeyExpanded windows s
  let site := publicKeyMultiplySite windows s
  have bottom := subAligned s.sp 96 (by have := call.available; omega) (by decide) (beq_iff_eq.mp call.aligned)
  have initial := publicKey_linkedEntryEventsFromCaller call.entry call.running call.code call.aligned bottom
    call.available call.read call.stable call.write
  have rootFrame := publicKeySaved_effect s call.aligned bottom (fun i =>
    (publicKey_savedSlot_grants windows s call.available call.read call.stable call.write i).2)
  have cursor := publicKey_entryCursor windows base s call.entry call.running call.aligned bottom
    call.available call.read call.stable call.write
  have linked : LinkedPath s entry := ⟨_, initial.1⟩
  have native := expand_replays windows (base + 832#64) entry expand.decoded initial.2.1
    (initial.1.keepsCode expandText) initial.2.2
  obtain ⟨_, done⟩ := linked.trans native.linked
  have expandedPC : expanded.pc = base + 48#64 := native.abi.returns.trans (expandBranchLink base s cursor.2.2.1)
  have expandedLive : expanded.status = .Running := native.abi.status.trans initial.2.2
  have expandedText := done.keepsCode call.code
  have args := multiplyArgsControl expanded
  have sitePC : site.pc = base + 60#64 := by
    rw [show site.pc = _ from args.1, expandedPC, BitVec.add_assoc]
    rfl
  have siteLive : site.status = .Running := args.2.trans expandedLive
  have prepared := PublicKeyPath.fragment publicKey_decodes.2.2.2.1 expandedPC expandedText siteLive
  have loaded := prepared.keepCode expandedText
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base site 60 (2384#64 - 60#64)
    (by decide) publicKey_decodes.2.2.2.2.1 sitePC loaded siteLive
  have forms : [Arm64.Instr.bl (2384#64 - 60#64)].all linkedInstruction = true := by decide +kernel
  have path : LinkedPath s (publicKeyMultiplyEntry windows s) :=
    (show LinkedPath s expanded from ⟨_, done⟩).trans (prepared.linked.trans (LinkedPath.from branch forms))
  have addr := multiplyBranchAddresses base site sitePC
  have active := (linkedBranch_effect site (2384#64 - 60#64)).status.trans siteLive
  have stack := (publicKeyMultiply_arguments windows s).2.2.2.2.1.trans
    (native.abi.stack.trans ((publicKeyExpand_arguments s).2.2.2.1.trans rootFrame.1))
  exact ⟨expandedPC, expandedText, sitePC, siteLive, addr.1, active, stack, addr.2, path⟩

end Crypto.Ed25519.PublicKey.ARM64
