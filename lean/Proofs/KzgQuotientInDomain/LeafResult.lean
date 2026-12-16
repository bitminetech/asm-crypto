import Proofs.KzgQuotientInDomain.Triple
import Proofs.KzgFrSub.Limbs
import Proofs.KzgFrAdd.Limbs

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (residue Outside Stored)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

structure LeafResult (ref : FrSub.ScalarBytes → FrSub.ScalarBytes → FrSub.ScalarBytes)
    (m n : Arm64.Memory) (p q z : Address) : Prop where
  stable : Outside ⟨z,32⟩ m n
  value : toLE 32 (residue n z) = ref (toLE 32 (residue m p)) (toLE 32 (residue m q))

theorem leafResult {m n : Arm64.Memory} {p q z : Address}
    {ref : FrSub.ScalarBytes → FrSub.ScalarBytes → FrSub.ScalarBytes}
    (valid : Region.Valid ⟨z,32⟩) (w : Words)
    (mem : n = writeLimbs m z w)
    (value : toLE 32 w.value = ref (toLE 32 (residue m p)) (toLE 32 (residue m q))) :
    LeafResult ref m n p q z := by
  have store := BatchInverse.stored_limbs m ⟨z,32⟩ valid rfl w
  rw [mem]
  exact ⟨store.frame,(congrArg (toLE 32) store.result).trans value⟩

end Crypto.Kzg.QuotientInDomain
