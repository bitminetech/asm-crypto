import Proofs.Secp256k1Verify.ScalarGeometry

namespace Crypto.Secp256k1.Verify
open Sign (order R2 product_lt)
open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure PowerData (m : Memory) (sp pool exponent : BitVec 64) (depth : Nat) : Prop where
  shape : ScalarGeometry sp pool depth
  literal : OrderAt m pool
  one : (readLimbs m (pool + 40#64)).value = encodeMont order 1
  valid : (⟨exponent,32⟩ : Region).Valid
  away : (work sp depth).Disjoint ⟨exponent,32⟩
  aligned : exponent.toNat % 8 = 0
  power : (readLimbs m exponent).value = order - 2

theorem PowerData.transport {m n sp pool exponent depth}
    (h : PowerData m sp pool exponent depth) (same : Stable m n sp depth) :
    PowerData n sp pool exponent depth := by
  have table : ClearRange sp depth pool 104 := ClearRange.region h.shape.valid h.shape.away
  have exp : ClearRange sp depth exponent 32 := ClearRange.region h.valid h.away
  exact ⟨h.shape,h.literal.transport same h.shape.valid h.shape.away,
    (congrArg Crypto.P256.ModAdd.Words.value (same.block table 40 (by decide))).trans h.one,
    h.valid,h.away,h.aligned,
    (congrArg Crypto.P256.ModAdd.Words.value (same.first exp (by decide))).trans h.power⟩

end Crypto.Secp256k1.Verify
