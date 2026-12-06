import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdate
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateExecute

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

structure CallerFinalDispatch (s : CPU) where
  args : SegmentAccess seedWrapperFinalImage seedWrapperFinal (seedWrapperUpdateReturn s) (seedWrapperFinalEntry s)
  save : SegmentAccess seedFinalizeFrameImage (callerEnter 0) (seedWrapperFinalEntry s)
    (seedFinalizeEntered (seedWrapperFinalEntry s))
  finalText : CallerText finalImage (seedWrapperFinalEntry s).pc 310 (seedFinalizeEntered (seedWrapperFinalEntry s))

set_option maxRecDepth 8192 in
theorem publicKeySHA_finalDispatch (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalizer : CallerText finalImage (s.pc - 2560#64) 310 s) :
    CallerFinalDispatch (expandSeedHashEntry (publicKeyExpandEntry s)) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let final := seedWrapperFinalEntry sha
  let frame := s.reg 2#5 - 1664#64
  have memory := publicKeySHAInit_memory s seed call geometry rights bytes
  have init := seedWrapperInitialization_fromMemory sha memory
  have inputs := publicKeySHA_updateInputs s seed call geometry rights bytes
  have before := seedWrapperUpdateArgs_fromText sha init memory.wrapper (publicKeySHA_pcEven s seed call geometry bytes)
  have placement := publicKeySHA_updatePlacement s seed call geometry rights bytes update stackRead
  have after {image : List (Array UInt8)} {address : Addr} {extent : Nat}
      (text : CallerText image address extent sha) :
      CallerText image address extent (seedWrapperUpdateReturn sha) := by
    have ready := seedWrapperInit_keepsText init text
    exact updatePlacement_keepsText placement (ready.segment before (by decide +kernel) rfl)
  have callArgs := seedWrapperFinalArgs_fromText sha init.data inputs.1 inputs.2 (after memory.wrapper)
    (publicKeySHA_pcEven s seed call geometry bytes)
  have expansion := publicKeyExpandPrefix_fromCaller s call.expand
  have finalAtSHA := expandPrefix_keepsText expand expansion (callerText_atExpandEntry call.expand.entry finalizer)
  have atFinal := (after finalAtSHA).segment callArgs (by decide +kernel) rfl
  have geometryFinal := seedWrapper_finalGeometry sha init.data inputs.1 inputs.2
  have view : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have expected : final.pc = s.pc - 2560#64 := by
    have returned := seedUpdateCall_result (seedWrapperUpdateEntry sha) inputs.1 inputs.2
    rw [show final.pc = _ from (seedWrapperFinal_effect (seedWrapperUpdateReturn sha)).1.pc,
      show (seedWrapperUpdateReturn sha).pc = _ from returned.returns, updateLink sha init.data, wrapperPc s seed view]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have even : final.pc.toNat % 2 = 0 := by
    rw [expected, BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    change ((s.pc.toNat + 18446744073709549056) % 2) = 0
    have same := call.pcAligned
    omega
  have shaStack : sha.reg 2#5 = frame + 1184#64 :=
    view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saveBase : savedBase final = frame + BitVec.ofNat 64 752 := by
    rw [geometryFinal.saved, ctx]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : (savedBase final).toNat % 8 = 0 := by
    rw [saveBase, BitVec.toNat_add]
    change (((s.reg 2#5 - 1664#64).toNat + 752) % 2 ^ 64) % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change ((2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 + 752 % 8) % 8 = 0
    have same := call.expand.entry.stackAligned
    omega
  have ram : RAMWindow (savedBase final) 104 := saveBase.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide)
  have writable : final.mem.canWrite (savedBase final) 104 = true := by
    rw [show final.mem = _ from congrArg CPU.mem (finalEntry_execute s), (execute_grants _ s _ 104).1, saveBase]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite _ (by omega)
  have text : CallerText finalImage final.pc 310 final := expected.symm ▸ atFinal
  have save : SegmentAccess seedFinalizeFrameImage (callerEnter 0) final (seedFinalizeEntered final) :=
    segmentFromLoadedText final.pc [] seedFinalizeFrameImage (finalImage.drop 14) (callerEnter 0)
      (by simp [byteLength]) even
      (by rw [List.nil_append, seedFinalizeFrameImage, List.take_append_drop]; exact text.loaded)
      310 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (seedFrameSave_rights final aligned ram writable a h).1)
      (fun a h => (seedFrameSave_rights final aligned ram writable a h).2)
  exact ⟨callArgs, save, text.segment save (by decide +kernel) rfl⟩

end Crypto.Ed25519.PublicKey.RISCV64
