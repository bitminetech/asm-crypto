import Proofs.Ed25519PublicKey.X86LinkedReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64

theorem wrapperOffsets (windows : Bool) (base : Val) :
    imageBase windows base .sha512 + 80#64 = imageBase windows base .shaInit ∧
    imageBase windows base .sha512 + 176#64 = imageBase windows base .shaUpdate ∧
    imageBase windows base .sha512 + 400#64 = imageBase windows base .shaFinal ∧
    imageBase windows base .shaFinal + 272#64 = imageBase windows base .shaBlocks := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, BitVec.add_assoc]

theorem expandOffsets (windows : Bool) (base : Val) :
    base + 1040#64 = imageBase windows base .expand ∧
    (base + 1040#64) + hashOffset windows = imageBase windows base .sha512 := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, hashOffset, BitVec.add_assoc]

attribute [local irreducible] finalReturned blockReturned wrapperReturned expandReturned

set_option maxRecDepth 8192 in
private theorem finalLinked {windows base authority s}
    (execution : SeedFinalExecution (imageBase windows base .shaFinal) authority s) :
    LinkedPath windows base authority s (finalReturned s) := by
  obtain ⟨_, events, block⟩ := execution.blocks
  have runBlock : LinkedPath windows base authority (finalBlockEntry s) (finalCompressed s) :=
    ⟨events, LinkedReplay.fromScalar (routine := .shaBlocks) (fun _ => by
        rw [(wrapperOffsets windows base).2.2.2]; rfl) block⟩
  exact (LinkedPath.fromScalar (routine := .shaFinal) (fun _ => rfl) execution.prelude).trans
    ((LinkedPath.fromCall (routine := .shaFinal) (fun _ => rfl) execution.call).trans
      (runBlock.trans (LinkedPath.fromScalar (routine := .shaFinal) (fun _ => rfl) execution.finish)))

set_option maxRecDepth 8192 in
theorem SeedWrapperExecution.linked {windows base authority s}
    (execution : SeedWrapperExecution (imageBase windows base .sha512) authority s) :
    LinkedPath windows base authority s (wrapperReturned s) := by
  obtain ⟨initEvents, init⟩ := execution.init
  have offsets := wrapperOffsets windows base
  have runInit : LinkedPath windows base authority (wrapperInitEntry s) (wrapperInitialized s) :=
    ⟨initEvents, LinkedReplay.fromMultiply (routine := .shaInit) (fun _ => by rw [offsets.1]; rfl) init⟩
  have runUpdate : LinkedPath windows base authority (wrapperUpdateEntry s) (wrapperUpdated s) :=
    .fromScalar (routine := .shaUpdate) (fun _ => by rw [offsets.2.1]; rfl) execution.update
  have final : SeedFinalExecution (imageBase windows base .shaFinal) authority (wrapperFinalEntry s) := by
    rw [← offsets.2.2.1]
    exact execution.finalize
  exact (LinkedPath.fromScalar (routine := .sha512) (fun _ => rfl) execution.setup).trans
    ((LinkedPath.fromCall (routine := .sha512) (fun _ => rfl) execution.callInit).trans
      (runInit.trans ((LinkedPath.fromScalar (routine := .sha512) (fun _ => rfl) execution.prepareUpdate).trans
        ((LinkedPath.fromCall (routine := .sha512) (fun _ => rfl) execution.callUpdate).trans
          (runUpdate.trans ((LinkedPath.fromScalar (routine := .sha512) (fun _ => rfl) execution.prepareFinal).trans
            ((LinkedPath.fromCall (routine := .sha512) (fun _ => rfl) execution.callFinal).trans
              ((finalLinked final).trans
                (LinkedPath.fromScalar (routine := .sha512) (fun _ => rfl) execution.ret)))))))))

set_option maxRecDepth 8192 in
theorem ExpandExecution.linked {windows base authority s}
    (execution : ExpandExecution windows (base + 1040#64) authority s) :
    LinkedPath windows base authority s (expandReturned windows s) := by
  have offsets := expandOffsets windows base
  have hash : SeedWrapperExecution (imageBase windows base .sha512) authority (expandSHAEntry windows s) := by
    rw [← offsets.2]
    exact execution.hash
  exact (LinkedPath.fromScalar (routine := .expand) (fun _ => by rw [offsets.1]; rfl) execution.prepare).trans
    ((LinkedPath.fromCall (routine := .expand) (fun _ => by rw [offsets.1]; rfl) execution.call).trans
      ((SeedWrapperExecution.linked hash).trans
        (LinkedPath.fromScalar (routine := .expand) (fun _ => by rw [offsets.1]; rfl) execution.ret)))

end Crypto.Ed25519.PublicKey.X86_64
