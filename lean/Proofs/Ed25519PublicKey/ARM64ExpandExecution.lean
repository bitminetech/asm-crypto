import Proofs.Ed25519PublicKey.ARM64ExpandReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.SHA512Block.ARM64 (WrapperPlacement SeedWrapperPath SeedFrameRestored SeedWrapperData
  seedWrapperProgram wrapperReturned seedWrapper_replays seedWrapper_reference)
open Crypto.Reference.SHA512Block (Word hashSeed)

structure ExpandTailFrame (s ready : Arm64.State) : Prop where
  aligned : (s.sp - 96#64) &&& 15#64 = 0#64
  read : ∀ i : Fin 12, ready.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 12, ready.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)
  stack : ready.sp = s.sp - 96#64 - 64#64
  status : ready.status = s.status

theorem expand_abi (windows : Bool) (s : Arm64.State)
    (frame : ExpandTailFrame s (expandClamped windows s)) :
    SeedFrameRestored s (expandClamped windows s) (expandReturned windows s) := by
  obtain ⟨pc, sp, live, memory, regs⟩ :=
    Crypto.AES128CTR.ARM64.caller_restores s (expandClamped windows s) 64#12
      frame.aligned frame.read frame.words frame.stack frame.status
  exact ⟨memory, sp, pc, live, regs⟩

structure ExpandPlacement (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  savedLive : (expandSaved s).status = .Running
  savedPC : (expandSaved s).pc = base + 32#64
  headerLive : (expandHeader s).status = .Running
  headerPC : (expandHeader s).pc = base + 56#64
  payloadLive : (expandPayload s).status = .Running
  payloadPC : (expandPayload s).pc = base + 84#64
  siteLive : (expandCallSite s).status = .Running
  sitePC : (expandCallSite s).pc = base + 92#64
  wrapperText : (seedWrapperProgram (base + expandHashOffset windows)).CodeLoaded (expandSHAEntry windows s).mem
  wrapper : WrapperPlacement (base + expandHashOffset windows) (expandSHAEntry windows s)
  expandTextAfter : (expandProgram windows base).CodeLoaded (expandDigest windows s).mem
  tailPC : (expandClamped windows s).pc = base + 124#64
  tailFrame : ExpandTailFrame s (expandClamped windows s)

structure ExpandExecution (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  setup : ExpandPath windows base s (expandCallSite s)
  link : Replay (expandProgram windows base) (expandCallSite s) [expandCall windows]
    [instructionObservation (expandCall windows) (expandCallSite s)] (expandSHAEntry windows s)
  hash : SeedWrapperPath (base + expandHashOffset windows) (expandSHAEntry windows s)
  clampReturn : ExpandPath windows base (expandDigest windows s) (expandReturned windows s)
  abi : SeedFrameRestored s (expandClamped windows s) (expandReturned windows s)

attribute [local irreducible] runDecoded wrapperReturned

set_option maxRecDepth 8192 in
theorem expand_replays (windows : Bool) (base : Word) (s : Arm64.State) (ready : ExpandPlacement windows base s)
    (entry : s.pc = base) (loaded : (expandProgram windows base).CodeLoaded s.mem) (live : s.status = .Running) :
    ExpandExecution windows base s := by
  have checks := expand_decodes windows
  have save : ExpandPath windows base s (expandSaved s) :=
    ExpandPath.fragment checks.1 (by simpa using entry) loaded ready.savedLive
  have head := ExpandPath.fragment checks.2.1 ready.savedPC (save.keepCode loaded) ready.headerLive
  have front := save.trans head
  have payload := ExpandPath.fragment checks.2.2.1 ready.headerPC (front.keepCode loaded) ready.payloadLive
  have descriptor := front.trans payload
  have args := ExpandPath.fragment checks.2.2.2.1 ready.payloadPC (descriptor.keepCode loaded) ready.siteLive
  have setup := descriptor.trans args
  obtain ⟨link, call⟩ := expandCall_replays windows base (expandCallSite s) ready.sitePC (setup.keepCode loaded) ready.siteLive
  have hash := seedWrapper_replays (base + expandHashOffset windows) (expandSHAEntry windows s) ready.wrapper
    call.target ready.wrapperText (call.live.trans ready.siteLive)
  have back : (expandDigest windows s).pc = base + 96#64 := hash.abi.returns.trans call.link
  have clamp := ExpandPath.fragment checks.2.2.2.2.2.1 back ready.expandTextAfter (ready.tailFrame.status.trans live)
  have abi := expand_abi windows s ready.tailFrame
  have ret := ExpandPath.fragment checks.2.2.2.2.2.2 ready.tailPC
    (clamp.keepCode ready.expandTextAfter) (abi.status.trans live)
  exact ⟨setup, link, hash, clamp.trans ret, abi⟩

structure ExpandData (windows : Bool) (s : Arm64.State) (seed : Vector UInt8 32) : Prop where
  hash : SeedWrapperData (expandSHAEntry windows s) seed
  clamp : ClampAccess (expandDigest windows s)
  nativeHashDst : (expandSHAEntry windows s).readReg64 .x1 = s.readReg64 .x0
  clampDst : clampOutput (expandDigest windows s) = s.readReg64 .x0

set_option maxRecDepth 8192 in
theorem expand_reference (windows : Bool) (base : Word) (s : Arm64.State) (seed : Vector UInt8 32)
    (ready : ExpandPlacement windows base s) (data : ExpandData windows s seed) (j : Fin 32) :
    (expandReturned windows s).mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 j.val) =
      (Crypto.Ed25519.PublicKey.prunedBytes (hashSeed seed))[j.val].toBitVec := by
  have hash (i : Fin 64) :
      (expandDigest windows s).mem.read8 (clampOutput (expandDigest windows s) + BitVec.ofNat 64 i.val) =
      (hashSeed seed)[i.val].toBitVec := by
    rw [data.clampDst, ← data.nativeHashDst]
    exact seedWrapper_reference (base + expandHashOffset windows) (expandSHAEntry windows s) seed ready.wrapper data.hash i
  rw [(expand_abi windows s ready.tailFrame).memory, ← data.clampDst]
  exact clamp_reference (expandDigest windows s) data.clamp (hashSeed seed) hash j

end Crypto.Ed25519.PublicKey.ARM64
