import Proofs.Secp256k1Decompress.PointView

namespace Crypto.Secp256k1.Decompress

open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (toBE)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

def matchesOutput (ref : Option (Vector UInt8 64)) (code : BitVec 64)
    (r : Region) (before after : Arm64.Memory) : Prop :=
  match ref with
  | none => code = 5#64 ∧ ∀ p, r.Contains p → after.cells p = before.cells p
  | some expected => code = 0#64 ∧ ∀ i : Fin 64,
      after.read8 (r.base + BitVec.ofNat 64 i.val) = (expected.get i).toBitVec

theorem matchesOutput.transfer {ref code newCode r before after actual}
    (h : matchesOutput ref code r before after) (status : newCode = code)
    (valid : r.Valid) (size : r.bytes = 64)
    (same : ∀ p, r.Contains p → actual.cells p = after.cells p) :
    matchesOutput ref newCode r before actual := by
  subst newCode
  cases ref with
  | none => exact And.intro h.1 (fun p hit => (same p hit).trans (h.2 p hit))
  | some expected =>
    refine And.intro h.1 (fun i => ?_)
    exact (read8_of_cell _ (same _ (caller_region_contains_offset _ valid i.val
      (by rw [size]; exact i.isLt)))).trans (h.2 i)

theorem combine (m : Arm64.Memory) (p : BitVec 64) (xy : Nat × Nat)
    (x : ∀ i : Fin 32, m.read8 (p + BitVec.ofNat 64 i.val) = ((toBE 32 xy.1).get i).toBitVec)
    (y : ∀ i : Fin 32, m.read8 (p + 32#64 + BitVec.ofNat 64 i.val) = ((toBE 32 xy.2).get i).toBitVec)
    (i : Fin 64) : m.read8 (p + BitVec.ofNat 64 i.val) = ((encode xy).get i).toBitVec := by
  change m.read8 _ = (encode xy)[i.val].toBitVec
  unfold encode
  by_cases small : i.val < 32
  · rw [Vector.getElem_append_left small]
    exact x ⟨_,small⟩
  · let j : Fin 32 := ⟨i.val - 32,by omega⟩
    have offset : 32 + j.val = i.val := by dsimp [j]; omega
    have eq := y j
    rw [BitVec.add_assoc,show 32#64 = BitVec.ofNat 64 32 from rfl,← BitVec.ofNat_add,offset] at eq
    rw [Vector.getElem_append_right i.isLt (by omega : 32 ≤ i.val)]
    exact eq

end Crypto.Secp256k1.Decompress
