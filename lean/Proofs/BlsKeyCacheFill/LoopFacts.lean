import Proofs.BlsKeyCacheFill.Temporary

namespace Crypto.BlsKeyCacheFill

open Crypto.BlsEthAggregatePubkeys (Stack)
open Crypto.Baseline (Region)
variable {r : Request} {i : Nat} {f : Stack} {m n : Arm64.Memory}

theorem Request.Valid.stop_small (v : r.Valid) : r.stop < 2^64 := by
  have size := v.cacheValid
  change r.args.cache.toNat + r.size ≤ 2^64 at size
  have := v.fits
  unfold Request.stop limit
  omega

theorem end_test (v : r.Valid) (small : i < 2^64) :
    BitVec.ofNat 64 i < BitVec.ofNat 64 r.stop ↔ i < r.stop := by
  rw [BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt v.stop_small]

theorem request_stop (m : Arm64.Memory) (args : Args) :
    clipped (m.read64 args.firstPtr) (m.read64 args.countPtr) (m.read64 (args.cache + 24#64)) =
      BitVec.ofNat 64 (Request.read m args).stop := by
  simp only [Request.stop,Request.read]
  rw [← clipped_value]
  simp

theorem Cursor.request (c : Cursor r m n i) (v : r.Valid) (original : Request.read m r.args = r) :
    Request.read n r.args = r := (c.read_eq v).trans original

theorem Cursor.current (c : Cursor r m n i) (v : r.Valid) (test : i < r.stop)
    (good : f.Good) (apart : Apart r f.area) : Space r i f :=
  ⟨v,⟨c.start,test⟩,good,apart⟩

theorem Cursor.hit (c : Cursor r m n i) (v : r.Valid) (hi : r.active i) :
    (r.entryAt n i).hit (r.keyAt n i) ↔ (r.entryAt m i).hit (r.keyAt m i) := by
  rw [c.old_eq v hi,c.key_eq v hi]

theorem Cursor.tag (c : Cursor r m n i) (v : r.Valid) (hi : r.active i) :
    n.read64 (r.slot i).base = m.read64 (r.slot i).base :=
  congrArg Entry.status (c.old_eq v hi)

end Crypto.BlsKeyCacheFill
