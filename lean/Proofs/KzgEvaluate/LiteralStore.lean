import Proofs.KzgEvaluate.Scanning

namespace Crypto.Kzg.Evaluate
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.BatchInverse (Stack FieldCall Stored)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

def literalWords (b : Bool) : Words :=
  if b then ⟨0,0,0,4503599627370496#64⟩ else ⟨4096,0,0,0⟩

theorem width_literal : (literalWords true).value = encodeValue (Fr.ofNat 4096).inverse := by
  rw [inverse_width]
  rfl

variable {r : Request} {f : Stack} {m n : Arm64.Memory} {v : Nat}

theorem Layout.accInside (l : Layout r f) : ∀ p, (acc f).Contains p → f.area.Contains p := by
  rw [acc_eq]
  exact l.good.inside _ _ (by have := l.good.fits;unfold Stack.bytes;omega)

theorem Preserved.constant (l : Layout r f) (store : Stored (acc f) m n v) : Preserved r f m n :=
  Preserved.stack store.frame l.accInside l.accumulator.saved

end Crypto.Kzg.Evaluate
