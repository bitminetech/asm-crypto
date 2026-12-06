import Proofs.Ed25519PublicKey.RISCV64CallerSHASeedGeometry
import Proofs.SHA512Block.RISCV64SeedLengthBranch

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private theorem savedOffset (ctx a b c : Addr) :
    ctx - 112#64 + a + b - (ctx + c) = 0#64 - 112#64 + a + b - c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.zero_add]
  calc
    ctx + -112#64 + a + b + (-ctx + -c) =
      (ctx + -ctx) + (-112#64 + a + b + -c) := by ac_rfl
    _ = _ := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

theorem updateLink (s : CPU) (inv : SeedInitInput (seedWrapperInitEntry s)) :
    (seedWrapperUpdateEntry s).reg 1#5 = s.pc + 46#64 := by
  have init := seedInitCall_result _ inv
  rw [seedWrapperUpdateEntry, (seedWrapperUpdate_effect _).1.ra,
    show (seedWrapperInitReturn s).pc = _ from init.returns, seedWrapperInitEntry,
    (seedWrapperInit_effect _).1.ra, seedWrapperEntered, (caller_enter_execution s 208).2.1,
    BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

set_option maxRecDepth 8192 in
theorem seedWrapper_updateSaved (s : CPU) (init : SeedInitInput (seedWrapperInitEntry s))
    (even : s.pc.toNat % 2 = 0) : SeedUpdateSaved (seedWrapperUpdateEntry s) := by
  let update := seedWrapperUpdateEntry s
  have view : WrapperUpdateEntryView s (seedUpdateEntered update) := wrapperUpdateEntry_view s init
  refine ⟨?_, ?_⟩
  · rw [show update.reg 1#5 = _ from updateLink s init]
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even]
    decide
  · intro i j
    dsimp only
    have base : savedBase update = (seedUpdateEntered update).reg 2#5 := (enter_stack update 0).symm
    rw [base, view.sp, contextCount, contextBuffer, view.ctx, savedOffset, savedOffset]
    exact (show ∀ (i : Fin 13) (j : Fin 8),
      8 ≤ (0#64 - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 64#64).toNat ∧
      32 ≤ (0#64 - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) i j

theorem publicKeySHA_pcEven (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : Crypto.Ed25519.PublicKey.CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    (expandSeedHashEntry (publicKeyExpandEntry s)).pc.toNat % 2 = 0 := by
  have entry := expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have aligned := call.pcAligned
  rw [wrapperPc s seed entry, BitVec.sub_eq_add_neg, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  change (s.pc.toNat + 18446744073709548672) % 2 = 0
  omega

set_option maxRecDepth 8192 in
theorem publicKeySHA_updateInputs (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : Crypto.Ed25519.PublicKey.CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    let sha := expandSeedHashEntry (publicKeyExpandEntry s)
    SeedUpdateInput (seedUpdateEntered (seedWrapperUpdateEntry sha)) ∧
      SeedUpdateSaved (seedWrapperUpdateEntry sha) := by
  let sha := expandSeedHashEntry (publicKeyExpandEntry s)
  have init : SeedInitInput (seedWrapperInitEntry sha) :=
    (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have seedGeometry := publicKeySHA_seedGeometry s seed geometry bytes
  exact ⟨seedWrapper_updateInput sha seed init seedGeometry,
    seedWrapper_updateSaved sha init (publicKeySHA_pcEven s seed call geometry bytes)⟩

set_option maxRecDepth 8192 in
theorem publicKeySHA_finalSeedData (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : Crypto.Ed25519.PublicKey.CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    let sha := expandSeedHashEntry (publicKeyExpandEntry s)
    let final := seedFinalizeEntered (seedWrapperFinalEntry sha)
    final.mem.read64 (final.reg 10#5 + 64#64) = 32#64 ∧
      SeedPrefixAvailable final seed ∧ inputHash final = Crypto.Reference.SHA512Block.initial := by
  let sha := expandSeedHashEntry (publicKeyExpandEntry s)
  have init : SeedInitInput (seedWrapperInitEntry sha) :=
    (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have seedGeometry := publicKeySHA_seedGeometry s seed geometry bytes
  have saved := seedWrapper_updateSaved sha init (publicKeySHA_pcEven s seed call geometry bytes)
  exact ⟨seedWrapper_finalCount sha seed init seedGeometry saved,
    seedWrapper_finalCopied sha seed init seedGeometry saved, seedWrapper_finalIV sha seed init seedGeometry saved⟩

end Crypto.Ed25519.PublicKey.RISCV64
