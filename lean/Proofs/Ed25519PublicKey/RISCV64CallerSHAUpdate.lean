import Proofs.Ed25519PublicKey.RISCV64SHAUpdateReturnAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

private theorem copyGuard_run (s : CPU) : seedCopyAfterGuard s = execute [seedCopyGuard] s := rfl

attribute [local irreducible] runSeedCopy execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeySHA_updatePlacement (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText image (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    SeedUpdateCallPlacement (seedWrapperUpdateEntry (expandSeedHashEntry (publicKeyExpandEntry s))) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let target := seedWrapperUpdateEntry sha
  let opened := seedUpdateEntered target
  let start := seedUpdateBeforeCopy opened
  let copied := runSeedCopy start 32
  let body := seedUpdateBody target
  let tail := seedUpdateReturning target
  let frame := s.reg 2#5 - 1664#64
  let base := s.pc - 2768#64
  have saveMemory := publicKeySHAUpdate_saveMemory s seed call geometry rights bytes update
  have save := seedUpdateSave_fromMemory target saveMemory
  have descriptor := publicKeySHA_updateDescriptorMemory s seed call geometry rights bytes update stackRead
  have inputs := publicKeySHA_updateInputs s seed call geometry rights bytes
  have front := seedUpdateCopyFront_fromMemory descriptor inputs.1
  have copyMemory := publicKeySHA_copyMemory s seed call geometry rights bytes update stackRead
  have copy := seedCopy_fromMemory copyMemory
  have copiedText := seedCopy_keepsText copyMemory 32 (by decide)
  have bodyText : CallerText image base 208 body :=
    copiedText.segment (copy.guard ⟨32, by decide⟩) (by decide +kernel) (copyGuard_run copied)
  have result := seedUpdateData_effect opened inputs.1
  have bodyPC : body.pc = base + 174#64 := by
    rw [show body.pc = _ from result.pc, descriptor.pc, BitVec.add_assoc]
    rfl
  have bodyEven : body.pc.toNat % 2 = 0 := by
    rw [show body.pc = _ from result.pc]
    exact forwardEven opened.pc 146 descriptor.even (by decide)
  have statusSplit : image.take 60 ++ seedUpdateStatusImage ++ image.drop 61 = image := by decide +kernel
  have status : SegmentAccess seedUpdateStatusImage seedFinalizeStatus body tail :=
    segmentFromLoadedText base (image.take 60) seedUpdateStatusImage (image.drop 61) seedFinalizeStatus
      bodyPC bodyEven (by rw [statusSplit]; exact bodyText.loaded) 208 bodyText.ram bodyText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have now := seedFinalizeStatus_effect body
  have tailText := bodyText.segment status (by decide +kernel) rfl
  have tailPC : tail.pc = base + 176#64 := by
    rw [show tail.pc = _ from now.2.2.2, bodyPC, BitVec.add_assoc]
    rfl
  have tailEven : tail.pc.toNat % 2 = 0 := by
    rw [show tail.pc = _ from now.2.2.2]
    exact forwardEven body.pc 2 bodyEven (by decide)
  have init := (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have view : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have shaStack : sha.reg 2#5 = frame + 1184#64 :=
    view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have context : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have sp : tail.reg 2#5 = frame + BitVec.ofNat 64 752 := by
    rw [show tail.reg 2#5 = _ from now.2.1, show body.reg 2#5 = _ from result.stack,
      (wrapperUpdateEntry_view sha init).sp, context]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : (tail.reg 2#5).toNat % 8 = 0 := by
    have same : tail.reg 2#5 = savedBase target := now.2.1.trans
      (result.stack.trans (enter_stack target 0))
    rw [same]
    exact saveMemory.stackWordAligned
  have startEval : start =
      execute (toUpdateDescriptor ++ seedUpdateInitial ++ seedUpdateCheckBlocks ++ seedUpdateCopySetup) s := by
    rw [execute_append, execute_append, execute_append, ← updateDescriptor_execute]
    rfl
  have readBack : ∀ j < 104, tail.mem.canRead (tail.reg 2#5 + BitVec.ofNat 64 j) 1 = true := by
    intro j fit
    let addr := frame + BitVec.ofNat 64 (752 + j)
    have before : s.mem.canRead addr 1 = true := stackRead (752 + j) (by omega)
    have atStart : start.mem.canRead addr 1 = true := by
      rw [show start.mem = _ from congrArg CPU.mem startEval]
      exact (execute_grants _ s addr 1).2 before
    have afterCopy := (copyRights start 32 addr).2 atStart
    have guarded : body = execute [seedCopyGuard] copied := copyGuard_run copied
    have afterGuard : body.mem.canRead addr 1 = true := by
      rw [show body.mem = _ from congrArg CPU.mem guarded]
      exact (execute_grants [seedCopyGuard] copied addr 1).2 afterCopy
    rw [show tail.mem = _ from now.2.2.1, sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact afterGuard
  have ending : SHAUpdateReturnMemory base tail :=
    ⟨tailText, tailPC, tailEven, aligned, sp.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide), readBack⟩
  exact ⟨save, ⟨front.descriptor, front.check, front.setup, copy⟩, status, seedUpdateReturn_fromMemory ending⟩

end Crypto.Ed25519.PublicKey.RISCV64
