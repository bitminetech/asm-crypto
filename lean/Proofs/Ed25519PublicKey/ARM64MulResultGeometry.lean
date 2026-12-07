import Proofs.Ed25519PublicKey.ARM64PointSlotGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

theorem inStack (sp : Word) (down off : Nat)
    (split : 1504 = down + off) : sp - BitVec.ofNat 64 down = sp - 1504#64 + BitVec.ofNat 64 off := by
  have sum : (1504#64 : Word) = BitVec.ofNat 64 down + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, ← split]
  rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem outputSeparation (src dst : Nat) (lower : src < dst) (bounded : dst ≤ 1504) :
    32 ≤ (BitVec.ofNat 64 src - BitVec.ofNat 64 dst).toNat := by
  have ft : src < 2^64 := by omega
  have tt : dst < 2^64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ft, Nat.mod_eq_of_lt tt, Nat.mod_eq_of_lt (by omega)]
  omega


end Crypto.Ed25519.PublicKey.ARM64
