import Reference.Ed25519FeMulRFC
import Proofs.X25519Mul.ProductLayout
import Proofs.X25519Mul.Reduction
import Proofs.X25519Mul.ScaleReduction
import Proofs.X25519Add.FieldLayout

namespace Crypto.Ed25519.FeMul

open Crypto.X25519.Add (Words ofLE_words addLastCarry38)
open Crypto.X25519.MulA24 (reduceWide)
open Crypto.X25519.Mul
open EthLib.Base.ByteOrder (ofLE toLE)

/-- The ARM reduction produces the exact RFC reference bytes, not only the residue. -/
theorem arm_reduction_exact (a b : Words) :
    (finishReduction (lowProductWords a b) (highProductWords a b)).bytes =
      reference a.bytes b.bytes := by
  apply (EthLib.Base.ByteOrder.toLE_ofLE _).symm.trans
  simp only [reference, ofLE_words, finish_reduction_value, product_words_value]

/-- The scaled reduction used by x86-64 and RV64 produces those same bytes. -/
theorem scaled_reduction_exact (a b : Words) :
    (addLastCarry38 (reduceWide (addScaledLow (lowProductWords a b)
      (highProductWords a b)))).bytes = reference a.bytes b.bytes := by
  apply (EthLib.Base.ByteOrder.toLE_ofLE _).symm.trans
  simp only [reference, ofLE_words, finish_scaled_value, product_words_value]

end Crypto.Ed25519.FeMul
