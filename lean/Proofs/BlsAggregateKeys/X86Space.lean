import Proofs.BlsAggregateKeys.X86Prepare
import Proofs.BlsAggregateKeys.Placement

namespace Crypto.BlsAggregateKeys.X86_64
open Crypto.Baseline (Address Region)
open Crypto.BlsFp2Mul (fieldRegion)

theorem init_space {f : Stack} {h : Header} {out one : Region}
    (v : Placement f h out one) : InitSpace f.low one.base := by
  have x : (⟨f.low,144⟩ : Region).Valid ∧
      (⟨f.low,144⟩ : Region).Disjoint (fieldRegion one.base) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using v.window 0 144 (by decide)
  have y := v.window 48 144 (by decide)
  exact ⟨v.poolValid,x.1,y.1,x.2,y.2⟩

end Crypto.BlsAggregateKeys.X86_64
