import Proofs.Ed25519PublicKey.RISCV64CallerSHAInit
import Proofs.SHA512Block.RISCV64SeedWrapperData

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private theorem offsetDistance (base : Addr) (offset distance : Nat)
    (h : offset + distance < 2^64) :
    (base + BitVec.ofNat 64 offset - (base - BitVec.ofNat 64 distance)).toNat =
      offset + distance := by
  have eq : base + BitVec.ofNat 64 offset - (base - BitVec.ofNat 64 distance) =
      BitVec.ofNat 64 (offset + distance) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 distance),
      BitVec.sub_add_cancel, BitVec.add_comm]
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

set_option maxRecDepth 8192 in
theorem publicKeySHA_seedGeometry (s : CPU) (seed : Vector UInt8 32)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    WrapperSeedGeometry (expandSeedHashEntry (publicKeyExpandEntry s)) seed := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  have view : ExpandHashEntryView (expandSave expand) sha seed :=
    expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have desc : seedWrapperDescriptor sha = sha.reg 2#5 := view.descriptor.trans view.stack.symm
  have source : seedWrapperSource sha = sha.reg 2#5 + 24#64 := by rw [view.source, view.stack]
  have saved : savedBase sha = sha.reg 2#5 - 112#64 := rfl
  have ctx : seedWrapperContext sha = sha.reg 2#5 - 320#64 := rfl
  have nested : (sha.reg 2#5 - 320#64) - 112#64 = sha.reg 2#5 - 432#64 := by
    rw [BitVec.sub_sub]
    rfl
  have count : (sha.reg 2#5 - 320#64) + 64#64 = sha.reg 2#5 - 256#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have buffer : (sha.reg 2#5 - 320#64) + 72#64 = sha.reg 2#5 - 248#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨view.len, view.seedBytes, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [desc, saved, ctx, nested, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    rw [offsetDistance _ (8 + i) 112 (by omega), offsetDistance _ (8 + i) 320 (by omega),
      offsetDistance _ (8 + i) 432 (by omega)]
    omega
  · intro i hi
    dsimp only
    rw [source, saved, ctx, nested, count, buffer, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
      ← BitVec.ofNat_add]
    rw [offsetDistance _ (24 + i) 112 (by omega), offsetDistance _ (24 + i) 320 (by omega),
      offsetDistance _ (24 + i) 432 (by omega), offsetDistance _ (24 + i) 256 (by omega),
      offsetDistance _ (24 + i) 248 (by omega)]
    omega

end Crypto.Ed25519.PublicKey.RISCV64
