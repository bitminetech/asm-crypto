import Proofs.Secp256k1Decompress.Arithmetic
import Proofs.Secp256k1LiftX.Output
import Proofs.Secp256k1LiftX.ByteView

namespace Crypto.Secp256k1.Decompress

open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000

private theorem split_append {n k : Nat} {x a : Vector UInt8 n} {y b : Vector UInt8 k}
    (h : x ++ y = a ++ b) : x = a ∧ y = b := by
  have flat := congrArg (fun v => v.toList) h
  simp only [Vector.toList_append] at flat
  obtain ⟨left,right⟩ := List.append_inj flat (by simp)
  constructor <;> apply Vector.toArray_inj.mp
  · exact Array.toList_inj.mp left
  · exact Array.toList_inj.mp right

private theorem recover (w : Words) (r : PointAdd.Montgomery)
    (h : toLE 32 w.value = toLE 32 r.raw.val) : w.value = r.raw.val := by
  have eq := congrArg ofLE h
  rw [ofLE_toLE,ofLE_toLE,Nat.mod_eq_of_lt (show w.value < 256^32 from w.value_lt),Nat.mod_eq_of_lt (r.lt.trans (by decide +kernel))] at eq
  exact eq

structure PointView (m : Arm64.Memory) (a : BitVec 64) (q : PointMul.Point) : Prop where
  x : (readLimbs m a).value = q.x.raw.val
  y : (readLimbs m (a + 32#64)).value = q.y.raw.val
  z : (readLimbs m (a + 64#64)).value = q.z.raw.val

theorem point_view {m : Arm64.Memory} {a : BitVec 64} {q : PointMul.Point}
    (h : LiftX.pointBytes m a = PointAdd.encode q) : PointView m a q := by
  unfold LiftX.pointBytes PointAdd.encode at h
  obtain ⟨xy,z⟩ := split_append h
  obtain ⟨x,y⟩ := split_append xy
  exact ⟨recover _ _ x,recover _ _ y,recover _ _ z⟩

theorem input_equal {r : Region} {m n : Arm64.Memory} (valid : r.Valid) (width : r.bytes = 33)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) : LiftX.bytesAt m r.base = LiftX.bytesAt n r.base := by
  apply Vector.toArray_inj.mp
  unfold LiftX.bytesAt
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i h
  have hit := caller_region_contains_offset r valid i (by rw [width]; exact List.mem_range.mp h)
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (same _ hit))

end Crypto.Secp256k1.Decompress
