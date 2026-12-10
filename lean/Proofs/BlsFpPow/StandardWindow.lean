import Proofs.BlsFpPow.Window

namespace Crypto.BlsFpPow.Standard

open EthLib.Cryptography.Bls (Fp)

/-- The pair records the accumulator and the reused dead table-zero slot. -/
def toScratch (pair : Fp × Fp) : Fp × Fp := (pair.1, pair.1 * pair.1)
def toAccumulator (pair : Fp × Fp) : Fp × Fp := (pair.2 * pair.2, pair.2)

def fourSquares (accumulator scratch : Fp) : Fp :=
  (toAccumulator (toScratch (toAccumulator (toScratch (accumulator, scratch))))).1

theorem fourSquares_eq (accumulator scratch : Fp) :
    fourSquares accumulator scratch = Crypto.BlsFpPow.squareFour accumulator := rfl

theorem fourSquares_power (base : Fp) (exponent : Nat) (scratch : Fp) :
    fourSquares (Fp.powNat base exponent) scratch = Fp.powNat base (exponent * 16) := by
  rw [fourSquares_eq]
  exact Crypto.BlsFpPow.square_four base exponent

theorem complete_window (base : Fp) (exponent : Nat) (fits : exponent < 16 ^ 96) :
    (Crypto.BlsFpPow.digitsFromHigh exponent (Crypto.BlsFpPow.rounds exponent 96)).foldl
      (Crypto.BlsFpPow.stepWindow base) 1 = Fp.powNat base exponent :=
  Crypto.BlsFpPow.run_scanned base exponent fits

end Crypto.BlsFpPow.Standard
