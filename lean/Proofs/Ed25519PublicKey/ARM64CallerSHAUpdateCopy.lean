import Proofs.Ed25519PublicKey.ARM64CallerSHAUpdate
import Proofs.SHA512Block.ARM64SeedUpdateTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

theorem updatePrefixPath {base : Word} {s : Arm64.State} (a : UpdateSetupTrace base s) :
    LinkedPath s (updateCopyStart s) := by
  have first := LinkedPath.from a.saved (by decide +kernel)
  have front := LinkedPath.from a.front (by decide +kernel)
  have guard := LinkedPath.from a.short (by decide +kernel)
  have args := LinkedPath.from a.tail (by decide +kernel)
  exact ((first.trans front).trans guard).trans args

private theorem copySourceDistance (root : Word) (i : Fin 32) :
    32 ≤ (root - 424#64 + BitVec.ofNat 64 i.val - (root - 680#64)).toNat := by
  have shift : root - 424#64 = root - 680#64 + 256#64 := by
    rw [show 680#64 = 424#64 + 256#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [shift, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 256 = 256#64 from rfl,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

private theorem copySourceAddr (root : Word) : root - 448#64 + 24#64 = root - 424#64 := by
  rw [show 448#64 = 424#64 + 24#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem copyTargetAddr (root : Word) : root - 752#64 + 72#64 = root - 680#64 := by
  rw [show 752#64 = 680#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem updateCopyOperands {windows : Bool} {base : Word} {s : Arm64.State}
    (a : CallerSHAUpdateStage windows base s) :
    (updateCopyStart (callerSHAUpdateState windows s)).readReg64 .x20 = s.sp - 424#64 ∧
    (updateCopyStart (callerSHAUpdateState windows s)).readReg64 .x11 = s.sp - 680#64 ∧
    (updateCopyStart (callerSHAUpdateState windows s)).readReg64 .x10 = 32#64 := by
  let up := callerSHAUpdateState windows s
  have front := updateFront_effect (updateSaved up) a.front
  have tail := updateTail_effect (updateFrontDone up) front.count
  refine ⟨?_, ?_, tail.count⟩
  · rw [show (updateCopyStart up).readReg64 .x20 = _ from tail.source,
      show (updateFrontDone up).readReg64 .x20 = _ from front.source,
      a.sourceOffset, a.descriptor, copySourceAddr]
  · rw [show (updateCopyStart up).readReg64 .x11 = _ from tail.target,
      show (updateFrontDone up).readReg64 .x19 = _ from front.context, a.context, copyTargetAddr]

set_option maxRecDepth 8192 in
theorem publicKey_shaUpdateCopyGrants {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAUpdateStage windows base s) :
    let shaBase := base + 832#64 + expandHashOffset windows + 160#64
    let update := callerSHAUpdateState windows s
    UpdateSetupTrace shaBase update ∧ SeedCopyGrants (updateCopyStart update) := by
  let up := callerSHAUpdateState windows s
  let shaBase := base + 832#64 + expandHashOffset windows + 160#64
  have prefixTrace := updateSetup_fromGrants stage.frame stage.front stage.entry stage.text stage.running
  have prefixPath := updatePrefixPath prefixTrace
  obtain ⟨_, rootReplay⟩ := stage.path.trans prefixPath
  have args := updateCopyOperands stage
  refine ⟨prefixTrace, ⟨args.2.2, ?_, ?_, ?_⟩⟩
  · intro i
    rw [show (updateCopyStart up).readReg64 .x20 = _ from args.1, inStack s.sp 424 1080 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    apply rootReplay.keepsReadable
    have rights := publicKey_stackGrants windows s call.available call.read call.stable call.write
      (1080 + i.val) 1 (by have := i.isLt; omega)
    cases windows <;> exact rights.1
  · intro i
    rw [show (updateCopyStart up).readReg64 .x11 = _ from args.2.1, inStack s.sp 680 824 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    apply rootReplay.keepsWritable
    have rights := publicKey_stackGrants windows s call.available call.read call.stable call.write
      (824 + i.val) 1 (by have := i.isLt; omega)
    cases windows <;> exact rights.2
  · intro i
    rw [show (updateCopyStart up).readReg64 .x20 = _ from args.1,
      show (updateCopyStart up).readReg64 .x11 = _ from args.2.1]
    exact copySourceDistance s.sp i

end Crypto.Ed25519.PublicKey.ARM64
