import Proofs.Ed25519PublicKey.ARM64CallerPowerLoop
import Proofs.Ed25519PublicKey.ARM64CallerPowerABI

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)

structure CallerPowerFinish (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  placement : PowerPlacement (base + 3792#64 + 976#64) (encPowerEntry (publicKeyEncodeEntry windows s))
  reference : PowerReturnMath (base + 3792#64 + 976#64) (encPowerEntry (publicKeyEncodeEntry windows s))
  abi : SeedFrameRestored (encPowerEntry (publicKeyEncodeEntry windows s))
    (powerCopied (base + 3792#64 + 976#64) (encPowerEntry (publicKeyEncodeEntry windows s)))
    (encPowered (base + 3792#64) (publicKeyEncodeEntry windows s))
  path : LinkedPath s (encPowered (base + 3792#64) (publicKeyEncodeEntry windows s))

private theorem nativePowerRestoreStatus (s : Arm64.State) (locals : BitVec 12)
    (aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded (callerLeave locals) s).status = s.status := by
  rw [leave_caller s locals aligned readable]
  rfl

private theorem powerRetStatus {base : Word} {s : Arm64.State} (tail : PowerTailAccess base s) :
    (powerReturned base s).status = (powerCopied base s).status :=
  (nativePowerRestoreStatus (powerStatusReady (powerCopied base s)) 64#12 tail.aligned tail.readable).trans
    (powerStatus_frame _).2.2.1

set_option maxRecDepth 8192 in
theorem publicKey_powerFinishFromStart {windows : Bool} {base : Word} {s : Arm64.State} {scope : BorrowScope}
    (start : CallerPowerStart windows base s) (text : PowerLoopText (base + 3792#64 + 976#64) s)
    (permissions : ScopedPermissions scope s.mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (base + 5864#64 + BitVec.ofNat 64 j.val)) :
    CallerPowerFinish windows base s := by
  let entry := encPowerEntry (publicKeyEncodeEntry windows s)
  let pb := base + 3792#64 + 976#64
  let done := powerFinished pb entry
  obtain ⟨_, ranStart⟩ := start.path
  have established := permissions.transport ranStart.keepsPermissions
  have last := powerPrefix_fromEntry start.loop start.index established outside 255 (by decide)
  have tailPath : LinkedPath (powerEntered entry) done := last.path
  have rights := start.loop.rights.transport tailPath
  have copy := powerTail_fromStack start.loop.stackFits start.loop.stackAligned last.stack
    (last.destination.trans start.front.outputAddress) rights
  have copyPC : (powerCopied pb entry).pc = pb + 144#64 := by
    rw [show (powerCopied pb entry).pc = _ from powerCopy_nextPC done copy.copy,
      show done.pc = pb + 128#64 from last.pc, BitVec.add_assoc]
    rfl
  have copyLive : (powerCopied pb entry).status = .Running := (powerCopy_status done copy.copy).trans last.live
  obtain ⟨_, toEntry⟩ := start.front.path
  have place : PowerPlacement pb entry :=
    ⟨start.front.entryPC, toEntry.keepsCode text.code, start.savedPC, start.savedLive, start.loop.live,
      powerRoundPlacements_fromEntry start.loop start.index established outside,
      last.pc, (start.loop.text.transport tailPath).code, copyPC, copyLive, (powerRetStatus copy).trans copyLive⟩
  have frame := start.front.seedFrame
  have tail := powerReturnMath_fromCallerStack place frame start.loop.stackFits start.loop.stackAligned
    start.front.entryStack start.front.inputAddress start.front.outputAddress start.front.rights
  have abi := powerABI_fromCallerStack place frame tail start.loop.stackFits start.loop.stackAligned
    start.front.entryStack start.front.inputAddress start.front.outputAddress start.front.rights
  have path := start.front.path.trans (power_replays pb entry place).linked
  exact ⟨place, tail, abi, path⟩

end Crypto.Ed25519.PublicKey.ARM64
