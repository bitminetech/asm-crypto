import Proofs.BlsAggregateKeys.ARMPrepare
import Proofs.BlsAggregateKeys.Placement

namespace Crypto.BlsAggregateKeys.ARM64
open Crypto.Baseline (Address Region)
open Crypto.BlsFp2Mul (fieldRegion)

theorem init_space {f : Stack} {h : Header} {out one : Region}
    (v : Placement f h out one) : InitSpace f.low one.base := by
  have x : (⟨f.low,48⟩ : Region).Valid ∧
      (⟨f.low,48⟩ : Region).Disjoint (fieldRegion one.base) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using v.window 0 48 (by decide)
  have y := v.window 48 48 (by decide)
  exact ⟨v.poolValid,x.1,y.1,fun p hit => x.2 p ⟨hit.2,hit.1⟩,fun p hit => y.2 p ⟨hit.2,hit.1⟩⟩

end Crypto.BlsAggregateKeys.ARM64
