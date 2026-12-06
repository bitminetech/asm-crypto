import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateAdmission
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateDescriptorAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff caller_read_of_bytes)

def toUpdateDescriptor : List Op :=
  publicKeySaveCode ++ publicKeyExpandCall ++ expandPrefixCode ++
    (callerEnter 208 ++ seedWrapperInit ++ Crypto.SHA512.rvOps ++ seedWrapperUpdate) ++ callerEnter 0

set_option maxRecDepth 8192 in
theorem updateDescriptor_execute (s : CPU) :
    seedUpdateEntered (seedWrapperUpdateEntry (expandSeedHashEntry (publicKeyExpandEntry s))) =
      execute toUpdateDescriptor s := by
  rw [toUpdateDescriptor, execute_append, execute_append, ← hashEntry_eq, ← seedWrapperUpdateEntry_execute]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeySHA_updateDescriptorMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText Crypto.SHA512SeedImage.RISCV64.update (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    SHAUpdateDescriptorMemory (s.pc - 2768#64) (seedUpdateEntered (seedWrapperUpdateEntry
      (expandSeedHashEntry (publicKeyExpandEntry s)))) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let target := seedWrapperUpdateEntry sha
  let opened := seedUpdateEntered target
  let frame := s.reg 2#5 - 1664#64
  have initial := publicKeySHAInit_memory s seed call geometry rights bytes
  have init := seedWrapperInitialization_fromMemory sha initial
  have saveMemory := publicKeySHAUpdate_saveMemory s seed call geometry rights bytes update
  have save := seedUpdateSave_fromMemory target saveMemory
  have view := wrapperUpdateEntry_view sha init.data
  have bound : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have targetPC : target.pc = s.pc - 2768#64 := by
    rw [show target.pc = _ from seedWrapperUpdate_pc sha init.data, wrapperPc s seed bound]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pc : opened.pc = s.pc - 2768#64 + 28#64 :=
    (caller_enter_execution target 0).2.1.trans (congrArg (fun p : Addr => p + 28#64) targetPC)
  have loadedAt : CallerText Crypto.SHA512SeedImage.RISCV64.update (s.pc - 2768#64) 208 target :=
    targetPC ▸ saveMemory.text
  have text := loadedAt.segment save (by decide +kernel) rfl
  have even : opened.pc.toNat % 2 = 0 := by
    rw [show opened.pc = _ from (caller_enter_execution target 0).2.1, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, saveMemory.pcEven]
    decide
  have shaStack : sha.reg 2#5 = frame + 1184#64 :=
    bound.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have descriptor : opened.reg 11#5 = frame + 1184#64 :=
    view.src.trans (bound.descriptor.trans (bound.stack.symm.trans shaStack))
  have lengthAt : opened.reg 11#5 + 16#64 = frame + BitVec.ofNat 64 1200 := by
    rw [descriptor, BitVec.add_assoc]
    rfl
  have offsetAt : opened.reg 11#5 + 8#64 = frame + BitVec.ofNat 64 1192 := by
    rw [descriptor, BitVec.add_assoc]
    rfl
  have countAt : opened.reg 10#5 + 64#64 = frame + BitVec.ofNat 64 928 := by
    rw [view.ctx, ctx, BitVec.add_assoc]
    rfl
  have frameAlign : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have align := call.expand.entry.stackAligned
    omega
  have alignment (k : Nat) (h : k % 8 = 0) : (frame + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    apply aligned_add _ _ frameAlign
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    exact h
  have run : opened = execute toUpdateDescriptor s := updateDescriptor_execute s
  have readable (k : Nat) (fits : k + 8 ≤ 1664) (aligned : k % 8 = 0) :
      (Access.read (frame + BitVec.ofNat 64 k) .double).permitted opened.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨alignment k aligned, ?_⟩
    rw [show opened.mem = _ from congrArg CPU.mem run]
    apply (execute_grants toUpdateDescriptor s _ 8).2
    apply caller_read_of_bytes
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stackRead _ (by omega)
  have written : (Access.write (frame + BitVec.ofNat 64 928) .double).permitted opened.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨alignment 928 (by decide), ?_⟩
    rw [show opened.mem = _ from congrArg CPU.mem run, (execute_grants toUpdateDescriptor s _ 8).1]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite _ (by omega)
  exact ⟨text, pc, even, offsetAt.symm ▸ readable 1192 (by decide) (by decide),
    lengthAt.symm ▸ readable 1200 (by decide) (by decide), countAt.symm ▸ readable 928 (by decide) (by decide),
    countAt.symm ▸ written, offsetAt.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide),
    lengthAt.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide),
    countAt.symm ▸ call.expand.entry.stackRAM.offset (by decide) (by decide)⟩

end Crypto.Ed25519.PublicKey.RISCV64
