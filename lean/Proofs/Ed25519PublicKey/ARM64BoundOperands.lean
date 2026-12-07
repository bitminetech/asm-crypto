import Proofs.Ed25519PublicKey.ARM64CallerMulRoundResources
import Proofs.Ed25519PublicKey.ARM64NeutralPoint
import Proofs.Ed25519PublicKey.ARM64CoefficientPlacement
import Proofs.Ed25519PublicKey.ARM64MulOperandBinding
import Proofs.Ed25519PublicKey.ARM64CallerSavedFrame
import Proofs.Ed25519PublicKey.ARM64CallerExpandData
import Proofs.Ed25519PublicKey.ARM64MulRoundGeometry
import Proofs.Ed25519PublicKey.ARM64MulCounter
import Proofs.Ed25519PublicKey.ARM64PublicKeyScalarBinding
import Proofs.Ed25519PublicKey.ARM64PublicKeyBindings
import Proofs.Ed25519PublicKey.ARM64CallerStack
import Proofs.Ed25519PublicKey.CallerGeometry
import Proofs.Ed25519PublicKey.ARM64MulBoundaryTrace
import Proofs.Ed25519PublicKey.ARM64EncoderTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedTwiceCoefficient reference)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored SeedWrapperSource)

attribute [local irreducible] publicKeyEncoded publicKeyReadyReturn publicKeyReturned
  publicKeyExpanded publicKeyMultiplied mulEntered mulPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_bindOperands {windows base s seed}
    (path : PublicKeyPlacement windows base s)
    (hash : SeedWrapperSource (expandSHAEntry windows (publicKeyExpandEntry s)) seed)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (loadedBase : BasePointLoaded s (base + 6160#64))
    (loadedCoefficient : fieldAt s (base + 5928#64) = linkedTwiceCoefficient)
    (keptAfterExpand : ∀ (i : Fin 12) (j : Fin 8),
      let addr := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      (publicKeyExpanded windows s).mem.cells addr = (publicKeySaved s).mem.cells addr)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem) :
    PublicKeyReferencePlacement windows base s seed ∧
      MulPublicInvocation (base + 2384#64) (publicKeyMultiplyEntry windows s) ∧
      SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
        (publicKeyMultiplied windows s) ∧
      EncoderPublicInvocation (base + 3792#64) (publicKeyEncodeEntry windows s) := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64 :=
    subAligned s.sp 96 (by omega) (by decide) (beq_iff_eq.mp aligned)
  have expand := publicKey_expandData path geometry aligned frameAligned read stable write hash
  have grants i := publicKey_savedSlot_grants windows s available read stable write i
  have mulEntryFrame := publicKey_mulFrame path geometry aligned frameAligned read stable write
  obtain ⟨baseCopy, neutralGrants⟩ := publicKey_mulInitialGrants path geometry aligned frameAligned read stable write
    readBase mulEntryFrame
  have resources := publicKey_mulRoundResources path geometry aligned frameAligned read stable write mulEntryFrame
    baseCopy neutralGrants
  have mulReturn := publicKey_mulReturnMath path geometry aligned frameAligned read stable write mulEntryFrame
    baseCopy neutralGrants resources
  have mulFrame : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
      (publicKeyMultiplied windows s) := by
    unfold publicKeyMultiplied
    exact publicKey_mulABI path aligned frameAligned (fun i => (grants i).2) mulEntryFrame baseCopy neutralGrants
      resources mulReturn
  have entryGeometry := mulBaseSaved_geometry (publicKeyMultiplyEntry windows s) mulEntryFrame baseCopy
  have initial := mulEntered_initial (publicKeyMultiplyEntry windows s) basePoint (signingScalar seed)
    entryGeometry.2.1 neutralGrants
  have expanded : SeedFrameRestored (publicKeyExpandEntry s) (expandClamped windows (publicKeyExpandEntry s))
      (publicKeyExpanded windows s) := by
    unfold publicKeyExpanded
    exact expand_abi windows (publicKeyExpandEntry s) path.expand.tailFrame
  obtain ⟨destination, pointRead⟩ :=
    publicKeyEncode_bindings windows s aligned frameAligned (fun i => (grants i).2) expanded mulFrame
  have sLive : s.status = .Running :=
    (publicKeySaved_effect s aligned frameAligned (fun i => (grants i).2)).2.2.2.symm.trans path.saveLive
  have encodedLive : (publicKeyEncoded windows base s).status = .Running := by
    unfold publicKeyEncoded
    exact path.encode.returned
  obtain ⟨power, timingPower⟩ := publicKey_encoderPowerWithResources path geometry aligned frameAligned read stable write mulFrame.stack
  have fields := encoder_fieldsFromPower path.encode power
  have restore := publicKey_encoderRestoreGrants path geometry aligned frameAligned read stable write mulFrame.stack power
  have afterPower : EncodeAfterPowerPlacement (base + 3792#64) (publicKeyEncodeEntry windows s) :=
    ⟨fields.x, fields.y, fields.inverseX, fields.inverseY, fields.rawX, fields.rawY,
     fields.savedX, fields.savedY, fields.target, restore.aligned, restore.read⟩
  have encoder : EncodeReferencePlacement (base + 3792#64) (publicKeyEncodeEntry windows s) :=
    ⟨afterPower, power.power, power.z⟩
  have readyStack := publicKey_readyReturnStack path geometry aligned frameAligned read stable write mulFrame.stack encoder
  have mulSP := mulEntry_stack path aligned frameAligned (fun i => (grants i).2)
  have preserved (i : Fin 12) (j : Fin 8) :=
    (publicKey_keepsSaveAfterExpand path geometry mulSP mulEntryFrame baseCopy neutralGrants resources mulReturn
      mulFrame destination power fields restore i j).trans (keptAfterExpand i j)
  have saved := publicKeySavedFrame_of_preservation s (publicKeyReadyReturn windows base s) aligned frameAligned
    (fun i => (grants i).2) (fun i => (grants i).1) readyStack preserved
  obtain ⟨baseSeparate, baseValue⟩ := publicKey_basePointPlacement path geometry scope aligned frameAligned
    (fun i => (grants i).2) mulEntryFrame loadedBase
  have copiedBase := mulEntered_baseBinding (publicKeyMultiplyEntry windows s) mulEntryFrame baseCopy
    baseSeparate neutralGrants
  have initialBase := (congrArg Crypto.Ed25519.PublicKey.PointWords.point copiedBase).trans baseValue
  have coefficients := publicKey_coefficientPlacement path geometry scope loadedCoefficient
  have mulOperands := mulPrefix_operandBinding path.mul resources coefficients initialBase
  have mulData (i : Nat) (fits : i < 256) :
      MulRoundData (mulPrefix (publicKeyMultiplyEntry windows s) i) basePoint :=
    (mulRoundBoundOperands (path.mul.round ⟨i, fits⟩) (mulOperands i fits)).1
  have counter := mulPrefix_counter path.mul resources
  have scalarMemory := publicKey_scalarBinding path mulEntryFrame baseCopy neutralGrants resources
  have inputs : PublicKeyReferencePlacement windows base s seed :=
    ⟨expand, initial, mulData, counter, scalarMemory, mulReturn, encoder, pointRead,
      destination, encodedLive.trans sLive.symm, saved⟩
  have returned : (encodeReturned (base + 3792#64) (publicKeyEncodeEntry windows s)).pc =
      (publicKeyEncodeEntry windows s).readReg64 .lr := by
    have call : (publicKeyEncodeEntry windows s).readReg64 .lr = (publicKeyEncodeSite windows s).pc + 4#64 :=
      (linkedBranch_effect (publicKeyEncodeSite windows s) (3792#64 - 72#64)).link
    have done := path.encodedPC
    unfold publicKeyEncoded at done
    rw [call, path.encodeSite, BitVec.add_assoc]
    exact done
  have mulRet := mulFrame.returns
  unfold publicKeyMultiplied at mulRet
  exact ⟨inputs, ⟨path.mul, mulEntryFrame, baseCopy, neutralGrants, resources, mulReturn, mulRet⟩,
    mulFrame, ⟨path.encode, timingPower.save,
      ⟨path.encode.power, timingPower.powerSave, timingPower.powerSeed, power.power, timingPower.returns⟩,
      power, restore, returned⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scheduledResultFromOperands {windows base s seed}
    (path : PublicKeyPlacement windows base s)
    (hash : SeedWrapperSource (expandSHAEntry windows (publicKeyExpandEntry s)) seed)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (loadedBase : BasePointLoaded s (base + 6160#64))
    (loadedCoefficient : fieldAt s (base + 5928#64) = linkedTwiceCoefficient)
    (keptAfterExpand : ∀ (i : Fin 12) (j : Fin 8),
      let addr := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      (publicKeyExpanded windows s).mem.cells addr = (publicKeySaved s).mem.cells addr)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (env : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True)) :
    ∃ events out, LinkedReplay s events (publicKeyReturned windows base s) ∧
      LinkedSchedule env 0 s events out ∧
      fieldAt out (s.readReg64 .x1) = reference seed ∧ PublicKeyABI s out ∧
      ∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e) := by
  have bound := publicKey_bindOperands path hash readBase loadedBase loadedCoefficient keptAfterExpand
    geometry aligned read stable write scope
  exact publicKey_scheduledLocalResult path bound.1 geometry.outputValid scope env

end Crypto.Ed25519.PublicKey.ARM64
