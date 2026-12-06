import Proofs.Ed25519PublicKey.RISCV64SHASeedCopyAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 8192 in
theorem publicKeySHA_copyMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText Crypto.SHA512SeedImage.RISCV64.update (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    SHASeedCopyMemory (s.pc - 2768#64)
      (seedUpdateBeforeCopy (seedUpdateEntered (seedWrapperUpdateEntry (expandSeedHashEntry (publicKeyExpandEntry s))))) := by
  let frame := s.reg 2#5 - 1664#64
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let opened := seedUpdateEntered (seedWrapperUpdateEntry sha)
  let copy := seedUpdateBeforeCopy opened
  have memory := publicKeySHA_updateDescriptorMemory s seed call geometry rights bytes update stackRead
  have inputs := publicKeySHA_updateInputs s seed call geometry rights bytes
  have front := seedUpdateCopyFront_fromMemory memory inputs.1
  have init := (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have view : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have shaStack : sha.reg 2#5 = frame + 1184#64 :=
    view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have src : copy.reg 9#5 = frame + BitVec.ofNat 64 1208 := by
    rw [show copy.reg 9#5 = _ from front.view.src,
      seedWrapper_updateSource sha seed init (publicKeySHA_seedGeometry s seed geometry bytes),
      view.source, ← view.stack, shaStack, BitVec.add_assoc]
    rfl
  have dst : copy.reg 7#5 = frame + BitVec.ofNat 64 936 := by
    rw [show copy.reg 7#5 = _ from front.view.dst, (wrapperUpdateEntry_view sha init).ctx, ctx, BitVec.add_assoc]
    rfl
  have run : copy = execute (toUpdateDescriptor ++ seedUpdateInitial ++ seedUpdateCheckBlocks ++ seedUpdateCopySetup) s := by
    rw [execute_append, execute_append, execute_append, ← updateDescriptor_execute]
    rfl
  have pc : copy.pc = s.pc - 2768#64 + 154#64 := by
    rw [show copy.pc = _ from front.view.pc, memory.pc, BitVec.add_assoc]
    rfl
  have even : copy.pc.toNat % 2 = 0 := by
    rw [show copy.pc = _ from front.view.pc]
    exact forwardEven opened.pc 126 memory.even (by decide)
  refine ⟨front.text, pc, even, front.view.count, ?_, src.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide),
    dst.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide), ?_, ?_⟩
  · intro i fit
    rw [show copy.reg 9#5 = _ from front.view.src, show copy.reg 7#5 = _ from front.view.dst]
    exact inputs.1.copyDisjoint i fit
  · intro i fit
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add, show copy.mem = _ from congrArg CPU.mem run]
    apply (execute_grants _ s _ 1).2
    exact stackRead _ (by omega)
  · intro i fit
    rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add, show copy.mem = _ from congrArg CPU.mem run]
    rw [(execute_grants _ s _ 1).1]
    simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, frame] using
      (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite (936 + i) (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
