import Proofs.BlsHashToG2Point.Preserve

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address)

/-- Loader bytes outside the permitted write set and the memory permissions
    needed by later calls must survive each nested call. -/
structure Retained (m n : Arm64.Memory) : Prop where
  perms : n.perm = m.perm
  reads : ∀ p k, m.canRead p k = true → n.canRead p k = true

namespace Retained
variable {m n w : Arm64.Memory}

theorem refl (m : Arm64.Memory) : Retained m m := ⟨rfl,fun _ _ x => x⟩

theorem trans (a : Retained m n) (b : Retained n w) : Retained m w :=
  ⟨b.perms.trans a.perms,fun p k h => b.reads p k (a.reads p k h)⟩

theorem write (a : Retained m n) (p : Address) : n.canWrite p 1 = m.canWrite p 1 := by
  simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Bool.and_true,a.perms]

end Retained

#print axioms Retained.refl
#print axioms Retained.trans
#print axioms Retained.write

end Crypto.BlsHashToG2Point
