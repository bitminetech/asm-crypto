import Proofs.Ed25519PublicKey.ARM64PublicKeyCallTrace
import Proofs.Ed25519PublicKey.ARM64ExpandPublicTrace
import Proofs.Ed25519PublicKey.ARM64MulBoundaryTrace
import Proofs.Ed25519PublicKey.ARM64EncoderTrace
import Proofs.Ed25519PublicKey.ARM64PublicKeyBindings

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)

structure PublicKeyTraceInvocation (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  caller : PublicKeyEntryCall windows base s
  native : PublicKeyPlacement windows base s
  expand : ExpandTraceInvocation windows (base + 832#64) (publicKeyExpandEntry s)
  multiply : MulPublicInvocation (base + 2384#64) (publicKeyMultiplyEntry windows s)
  multiplyABI : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
    (publicKeyMultiplied windows s)
  encode : EncoderPublicInvocation (base + 3792#64) (publicKeyEncodeEntry windows s)
  saved : PublicKeySavedFrame s (publicKeyReadyReturn windows base s)

private theorem trace_savedBottom {windows base s} (a : PublicKeyEntryCall windows base s) :
    (s.sp - 96#64) &&& 15#64 = 0#64 :=
  subAligned s.sp 96 (by have := a.available; omega) (by decide) (beq_iff_eq.mp a.aligned)

private theorem trace_savedWritable {windows base s} (a : PublicKeyEntryCall windows base s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
  (publicKey_savedSlot_grants windows s a.available a.read a.stable a.write i).2

private theorem expandArguments {windows base s} (a : PublicKeyEntryCall windows base s) :
    (publicKeyExpandEntry s).sp = s.sp - 288#64 ∧
    (publicKeyExpandEntry s).readReg64 .x0 = s.sp - 288#64 ∧
    (publicKeyExpandEntry s).readReg64 .x1 = s.readReg64 .x0 := by
  have save := publicKeySaved_effect s a.aligned (trace_savedBottom a) (trace_savedWritable a)
  have seed : (publicKeySaved s).readReg64 .x0 = s.readReg64 .x0 :=
    (decoded_register_frame (· == 0) publicKeySave s (by decide +kernel)).regs 0 (by decide)
  have args := publicKeyExpand_arguments s
  exact ⟨args.2.2.2.1.trans save.1, args.2.1.trans save.1, args.2.2.1.trans seed⟩

private theorem top_expandABI {windows base s} (a : PublicKeyTraceInvocation windows base s) :
    SeedFrameRestored (publicKeyExpandEntry s) (expandClamped windows (publicKeyExpandEntry s))
      (publicKeyExpanded windows s) :=
  expand_abi windows (publicKeyExpandEntry s) a.expand.decoded.tailFrame

private theorem top_expandStatus {windows base s} (a : PublicKeyTraceInvocation windows base s) :
    (publicKeyExpandEntry s).status = .Running :=
  (linkedBranch_effect (publicKeyExpandSite s) (832#64 - 44#64)).status.trans a.native.expandLive

private theorem publicKey_traceExpansion {windows base s t}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (sp : s.sp = t.sp) (seed : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ es, LinkedReplay s es (publicKeyExpanded windows s) ∧ LinkedReplay t es (publicKeyExpanded windows t) ∧
      (publicKeyExpanded windows s).sp = (publicKeyExpanded windows t).sp ∧ es.length ≤ 18464 := by
  obtain ⟨_, enterS, enterT, entryCount⟩ := publicKeyEntry_linkedTracePublic_count a.caller b.caller sp
  have argsS := expandArguments a.caller
  have argsT := expandArguments b.caller
  have addr := congrArg (· - 288#64) sp
  have stack := argsS.1.trans (addr.trans argsT.1.symm)
  have src := argsS.2.2.trans (seed.trans argsT.2.2.symm)
  have dst := argsS.2.1.trans (addr.trans argsT.2.1.symm)
  have linkS := (linkedBranch_effect (publicKeyExpandSite s) (832#64 - 44#64)).link
  have linkT := (linkedBranch_effect (publicKeyExpandSite t) (832#64 - 44#64)).link
  have lr := linkS.trans ((congrArg (· + 4#64) (a.native.expandSite.trans b.native.expandSite.symm)).trans linkT.symm)
  obtain ⟨_, ranS, ranT, expandCount⟩ := expand_linkedTracePublic_count a.expand b.expand (callerExpandPC a.native) (callerExpandPC b.native)
    a.native.expandText b.native.expandText (top_expandStatus a) (top_expandStatus b) stack src dst lr
  exact ⟨_, enterS.append ranS, enterT.append ranT,
    (top_expandABI a).stack.trans (stack.trans (top_expandABI b).stack.symm), by simp only [List.length_append]; omega⟩

private theorem mulArguments_linkedTrace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 48#64) (pcT : t.pc = base + 48#64)
    (siteS : (Crypto.ARM64.Imported.runDecoded publicKeyMultiplyArgs s).pc = base + 60#64)
    (siteT : (Crypto.ARM64.Imported.runDecoded publicKeyMultiplyArgs t).pc = base + 60#64)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : (Crypto.ARM64.Imported.runDecoded publicKeyMultiplyArgs s).status = .Running)
    (liveT : (Crypto.ARM64.Imported.runDecoded publicKeyMultiplyArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (linkedBranch (Crypto.ARM64.Imported.runDecoded publicKeyMultiplyArgs s) (2384#64 - 60#64)) ∧
      LinkedReplay t es (linkedBranch (Crypto.ARM64.Imported.runDecoded publicKeyMultiplyArgs t) (2384#64 - 60#64)) ∧ es.length = publicKeyMultiplyArgs.length + 1 :=
  publicKey_callArgumentsTrace_count (by decide) publicKey_decodes.2.2.2.1 (by decide +kernel) (by decide +kernel)
    publicKey_decodes.2.2.2.2.1 pcS pcT siteS siteT textS textT liveS liveT sp

private theorem encodeArguments_linkedTrace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 64#64) (pcT : t.pc = base + 64#64)
    (siteS : (Crypto.ARM64.Imported.runDecoded publicKeyEncodeArgs s).pc = base + 72#64)
    (siteT : (Crypto.ARM64.Imported.runDecoded publicKeyEncodeArgs t).pc = base + 72#64)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : (Crypto.ARM64.Imported.runDecoded publicKeyEncodeArgs s).status = .Running)
    (liveT : (Crypto.ARM64.Imported.runDecoded publicKeyEncodeArgs t).status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (linkedBranch (Crypto.ARM64.Imported.runDecoded publicKeyEncodeArgs s) (3792#64 - 72#64)) ∧
      LinkedReplay t es (linkedBranch (Crypto.ARM64.Imported.runDecoded publicKeyEncodeArgs t) (3792#64 - 72#64)) ∧ es.length = publicKeyEncodeArgs.length + 1 :=
  publicKey_callArgumentsTrace_count (by decide) publicKey_decodes.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
    publicKey_decodes.2.2.2.2.2.2.1 pcS pcT siteS siteT textS textT liveS liveT sp

private theorem publicKey_traceMultiply {windows base s t}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (sp : (publicKeyExpanded windows s).sp = (publicKeyExpanded windows t).sp) :
    ∃ es, LinkedReplay (publicKeyExpanded windows s) es (publicKeyMultiplied windows s) ∧
      LinkedReplay (publicKeyExpanded windows t) es (publicKeyMultiplied windows t) ∧
      (publicKeyMultiplied windows s).sp = (publicKeyMultiplied windows t).sp ∧ es.length ≤ 256 * 262960 + 288 := by
  obtain ⟨_, enterS, enterT, entryCount⟩ := mulArguments_linkedTrace a.native.expandedPC b.native.expandedPC a.native.mulSite
    b.native.mulSite a.native.expandedText b.native.expandedText a.native.mulLive b.native.mulLive sp
  have aArgs := publicKeyMultiply_arguments windows s
  have bArgs := publicKeyMultiply_arguments windows t
  have stack := aArgs.2.2.2.2.1.trans (sp.trans bArgs.2.2.2.2.1.symm)
  have dst := aArgs.1.trans ((congrArg (· + 64#64) sp).trans bArgs.1.symm)
  have scalar := aArgs.2.1.trans (sp.trans bArgs.2.1.symm)
  have table := aArgs.2.2.1.trans ((congrArg (· + 6112#64) (a.native.expandedPC.trans b.native.expandedPC.symm)).trans
    bArgs.2.2.1.symm)
  have linkA := (linkedBranch_effect (publicKeyMultiplySite windows s) (2384#64 - 60#64)).link
  have linkB := (linkedBranch_effect (publicKeyMultiplySite windows t) (2384#64 - 60#64)).link
  have lr := linkA.trans ((congrArg (· + 4#64) (a.native.mulSite.trans b.native.mulSite.symm)).trans linkB.symm)
  obtain ⟨_, runS, runT, mulCount⟩ := pointMul_linkedTracePublic_count a.multiply b.multiply stack dst scalar table lr
  exact ⟨_, enterS.append runS, enterT.append runT,
    a.multiplyABI.stack.trans (stack.trans b.multiplyABI.stack.symm),
    by
      have size : publicKeyMultiplyArgs.length + 1 ≤ 32 := by decide +kernel
      simp only [List.length_append, entryCount]
      omega⟩

private theorem trace_encoderDestination {windows base s} (a : PublicKeyTraceInvocation windows base s) :
    (publicKeyEncodeEntry windows s).readReg64 .x0 = s.readReg64 .x1 :=
  (publicKeyEncode_bindings windows s a.caller.aligned (trace_savedBottom a.caller)
    (trace_savedWritable a.caller) (top_expandABI a) a.multiplyABI).1

private theorem publicKey_traceEncode {windows base s t}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (sp : (publicKeyMultiplied windows s).sp = (publicKeyMultiplied windows t).sp)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ es, LinkedReplay (publicKeyMultiplied windows s) es (publicKeyEncoded windows base s) ∧
      LinkedReplay (publicKeyMultiplied windows t) es (publicKeyEncoded windows base t) ∧ es.length ≤ 255 * 8256 + 16928 := by
  obtain ⟨_, enterS, enterT, entryCount⟩ := encodeArguments_linkedTrace a.native.multipliedPC b.native.multipliedPC a.native.encodeSite
    b.native.encodeSite a.native.multipliedText b.native.multipliedText a.native.encodeLive b.native.encodeLive sp
  have aArgs := publicKeyEncode_arguments windows s
  have bArgs := publicKeyEncode_arguments windows t
  have stack := aArgs.2.2.1.trans (sp.trans bArgs.2.2.1.symm)
  have pt := aArgs.2.1.trans ((congrArg (· + 64#64) sp).trans bArgs.2.1.symm)
  have target := (trace_encoderDestination a).trans (dst.trans (trace_encoderDestination b).symm)
  have linkA := (linkedBranch_effect (publicKeyEncodeSite windows s) (3792#64 - 72#64)).link
  have linkB := (linkedBranch_effect (publicKeyEncodeSite windows t) (3792#64 - 72#64)).link
  have lr := linkA.trans ((congrArg (· + 4#64) (a.native.encodeSite.trans b.native.encodeSite.symm)).trans linkB.symm)
  obtain ⟨_, runS, runT, encodeCount⟩ := encoder_linkedTracePublic_count a.encode b.encode stack target pt lr
  exact ⟨_, enterS.append runS, enterT.append runT,
    by
      have size : publicKeyEncodeArgs.length + 1 ≤ 32 := by decide +kernel
      simp only [List.length_append, entryCount]
      omega⟩

def instructionBound : Nat := 18464 + (256 * 262960 + 288) + (255 * 8256 + 16928) + 32

set_option maxRecDepth 8192 in
theorem publicKey_linkedTracePublic_count {windows base s t}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay s es (publicKeyReturned windows base s) ∧
      LinkedReplay t es (publicKeyReturned windows base t) ∧ es.length ≤ instructionBound := by
  obtain ⟨_, expandS, expandT, expandedSP, expandCount⟩ := publicKey_traceExpansion a b stack src
  obtain ⟨_, mulS, mulT, multipliedSP, mulCount⟩ := publicKey_traceMultiply a b expandedSP
  obtain ⟨_, encS, encT, encCount⟩ := publicKey_traceEncode a b multipliedSP dst
  obtain ⟨_, retS, retT, retCount⟩ := publicKey_finishTrace_count a.saved b.saved a.native.encodedPC b.native.encodedPC a.native.retPC
    b.native.retPC a.native.encodedText b.native.encodedText a.native.retLive b.native.retLive
    a.native.returned b.native.returned stack lr
  exact ⟨_, ((expandS.append mulS).append encS).append retS,
    ((expandT.append mulT).append encT).append retT, by simp only [List.length_append, instructionBound]; omega⟩

set_option maxRecDepth 8192 in
theorem publicKey_linkedTracePublic {windows base s t}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay s es (publicKeyReturned windows base s) ∧
      LinkedReplay t es (publicKeyReturned windows base t) := by
  obtain ⟨es, a', b', _⟩ := publicKey_linkedTracePublic_count a b stack src dst lr
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
