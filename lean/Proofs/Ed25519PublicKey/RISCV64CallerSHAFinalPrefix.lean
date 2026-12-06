import Proofs.Ed25519PublicKey.RISCV64SHAFinalPrefixAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff caller_read_of_bytes)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeySHA_finalPrefixMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalizer : CallerText finalImage (s.pc - 2560#64) 310 s) :
    SHAFinalPrefixMemory (s.pc - 2560#64)
      (seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)))) := by
  let sha := expandSeedHashEntry (publicKeyExpandEntry s)
  let final := seedWrapperFinalEntry sha
  let opened := seedFinalizeEntered final
  let frame := s.reg 2#5 - 1664#64
  have dispatch := publicKeySHA_finalDispatch s seed call geometry rights bytes update stackRead finalizer
  have init := (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have inputs := publicKeySHA_updateInputs s seed call geometry rights bytes
  have view := seedWrapper_finalGeometry sha init inputs.1 inputs.2
  have seedData := publicKeySHA_finalSeedData s seed call geometry rights bytes
  have layout := (publicKeySHA_finalLayout s seed call geometry rights bytes).2
  have hashView := expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have finalBase : final.pc = s.pc - 2560#64 := by
    have returned := seedUpdateCall_result (seedWrapperUpdateEntry sha) inputs.1 inputs.2
    rw [show final.pc = _ from (seedWrapperFinal_effect (seedWrapperUpdateReturn sha)).1.pc,
      show (seedWrapperUpdateReturn sha).pc = _ from returned.returns, updateLink sha init, wrapperPc s seed hashView]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pc : opened.pc = s.pc - 2560#64 + 28#64 := by
    rw [show opened.pc = _ from (caller_enter_execution final 0).2.1, finalBase]
  have code : CallerText finalImage (s.pc - 2560#64) 310 opened := finalBase ▸ dispatch.finalText
  have align : opened.pc.toNat % 2 = 0 := by
    rw [show opened.pc = _ from view.pc]
    exact forwardEven sha.pc 412 (publicKeySHA_pcEven s seed call geometry bytes) (by decide)
  have countAddr : opened.reg 10#5 + 64#64 = frame + BitVec.ofNat 64 928 := by
    have buf : opened.reg 10#5 + 72#64 = frame + 936#64 := layout.buffer
    calc
      opened.reg 10#5 + 64#64 = (opened.reg 10#5 + 72#64) - 8#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      _ = _ := by rw [buf, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have padAddr : seedBuffer opened + 32#64 = frame + BitVec.ofNat 64 968 := by
    rw [layout.buffer, BitVec.add_assoc]
    rfl
  have run : opened = execute (toFinalEntry ++ callerEnter 0) s := by
    rw [execute_append, ← finalEntry_execute]
    rfl
  have countAlign : (frame + BitVec.ofNat 64 928).toNat % 8 = 0 := by
    apply aligned_add
    · change (s.reg 2#5 - 1664#64).toNat % 8 = 0
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
      change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
      have alignment := call.expand.entry.stackAligned
      omega
    · decide
  have read : (Access.read (opened.reg 10#5 + 64#64) .double).permitted opened.mem = true := by
    rw [countAddr]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨countAlign, ?_⟩
    rw [show opened.mem = _ from congrArg CPU.mem run]
    apply (execute_grants _ s _ 8).2
    apply caller_read_of_bytes
    intro j fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stackRead _ (by omega)
  have write : (Access.write (seedBuffer opened + 32#64) .byte).permitted opened.mem = true := by
    rw [padAddr]
    simp only [Access.permitted, Width.bytes, Nat.mod_one, beq_iff_eq, Bool.and_eq_true, true_and]
    rw [show opened.mem = _ from congrArg CPU.mem run, (execute_grants _ s _ 1).1]
    simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, frame] using
      (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite 968 (by decide)
  exact ⟨code, pc, align, seedData.1, read, write, countAddr.symm ▸
    call.expand.entry.stackRAM.offset (by decide) (by decide), padAddr.symm ▸
      call.expand.entry.stackRAM.offset (by decide) (by decide)⟩

end Crypto.Ed25519.PublicKey.RISCV64
