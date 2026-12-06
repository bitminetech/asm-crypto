import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateSave

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 8192 in
theorem seedWrapperUpdateEntry_execute (s : CPU) :
    seedWrapperUpdateEntry s =
      execute (callerEnter 208 ++ seedWrapperInit ++ Crypto.SHA512.rvOps ++ seedWrapperUpdate) s := by
  rw [execute_append, execute_append, execute_append]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeySHAUpdate_saveMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (update : CallerText Crypto.SHA512SeedImage.RISCV64.update (s.pc - 2768#64) 208 s) :
    SHAUpdateSaveMemory (seedWrapperUpdateEntry (expandSeedHashEntry (publicKeyExpandEntry s))) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let target := seedWrapperUpdateEntry sha
  have setup := publicKeyExpandPrefix_fromCaller s call.expand
  have memory := publicKeySHAInit_memory s seed call geometry rights bytes
  have init := seedWrapperInitialization_fromMemory sha memory
  have view : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have updateArgs := seedWrapperUpdateArgs_fromText sha init memory.wrapper
    (publicKeySHA_pcEven s seed call geometry bytes)
  have atSHA := expandPrefix_keepsText expand setup (callerText_atExpandEntry call.expand.entry update)
  have pre := seedWrapperInit_keepsText init atSHA
  have text := pre.segment updateArgs (by decide +kernel) rfl
  have pc : target.pc = s.pc - 2768#64 := by
    rw [show target.pc = _ from seedWrapperUpdate_pc sha init.data, wrapperPc s seed view]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have even : target.pc.toNat % 2 = 0 := by
    rw [show target.pc = _ from seedWrapperUpdate_pc sha init.data, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, publicKeySHA_pcEven s seed call geometry bytes]
    decide
  have shaStack : sha.reg 2#5 = (s.reg 2#5 - 1664#64) + 1184#64 :=
    view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = (s.reg 2#5 - 1664#64) + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have slot : savedBase target = (s.reg 2#5 - 1664#64) + BitVec.ofNat 64 752 := by
    have stack := (wrapperUpdateEntry_view sha init.data).sp
    have base : savedBase target = (seedUpdateEntered target).reg 2#5 := (enter_stack target 0).symm
    rw [base, stack, ctx]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have evenStack : (savedBase target).toNat % 8 = 0 := by
    rw [slot, BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    have align := call.expand.entry.stackAligned
    change ((2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 + 752 % 8) % 8 = 0
    omega
  refine ⟨pc.symm ▸ text, even, evenStack, ?_, ?_⟩
  · rw [slot]
    exact call.expand.entry.stackRAM.offset (k := 752) (size := 104) (by decide) (by decide)
  · have state : target =
      execute (callerEnter 208 ++ seedWrapperInit ++ Crypto.SHA512.rvOps ++ seedWrapperUpdate)
        (execute (publicKeySaveCode ++ publicKeyExpandCall ++ expandPrefixCode) s) := by
      exact (seedWrapperUpdateEntry_execute sha).trans
        (congrArg (execute (callerEnter 208 ++ seedWrapperInit ++ Crypto.SHA512.rvOps ++ seedWrapperUpdate)) (hashEntry_eq s))
    have same (p : Addr) : target.mem.perm p = s.mem.perm p := by
      rw [state, execute_perm, execute_perm]
    change target.mem.allPerm (fun p => p.w && !p.x) (savedBase target) 104 = true
    rw [allPerm_eq_of_perm same, slot]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite _ (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
