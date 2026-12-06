import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.SHA512OneShot

open Crypto.Baseline (Address)

theorem frameOffset (p base : Address) (pos extent width : Nat)
    (size : extent ≤ 2^64) (within : pos + width ≤ extent)
    (outside : extent ≤ (p - base).toNat) :
    width ≤ (p - (base + BitVec.ofNat 64 pos)).toNat := by
  by_contra! inside
  let delta := p - (base + BitVec.ofNat 64 pos)
  change delta.toNat < width at inside
  have narrow : delta.toNat + pos < 2^64 := by omega
  have address : p - base = delta + BitVec.ofNat 64 pos := by
    dsimp only [delta]
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pos < 2^64), Nat.mod_eq_of_lt narrow] at outside
  omega

end Crypto.SHA512OneShot
