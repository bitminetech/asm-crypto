import Proofs.BlsG1Mul.RISCVStandardAmbientResult

namespace Crypto.BlsG1Mul
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

theorem reference_infinity_canonical (k : Nat) (p : G1 Fp)
    (hz : (reference k p).z = 0) : reference k p = G1.zero := by
  by_cases z : (run k p 256 G1.zero).z = 0
  · exact canonicalize_infinity _ z
  · have eq := canonicalize_finite (run k p 256 G1.zero) z
    have contradiction : (run k p 256 G1.zero).z = 0 := by
      simpa only [reference,eq] using hz
    exact False.elim (z contradiction)

theorem actual_infinity_canonical
    (entry out : Crypto.RISCV64.CPU) (p : G1 Fp)
    (result : Standard.RISCV64.AmbientResult entry out p)
    (hz : (decode (readPoint out.mem (entry.reg 12#5))).z = 0) :
    pointValue out.mem (entry.reg 12#5) = coordinates (G1.zero : G1 Fp) := by
  have decoded := (decoded_point result.value).2
  have refz : (reference (readLimbs entry.mem (entry.reg 11#5)).value p).z = 0 := by
    simpa only [decoded] using hz
  have v := result.value
  rw [reference_infinity_canonical _ _ refz] at v
  exact v

#print axioms reference_infinity_canonical
#print axioms actual_infinity_canonical
end Crypto.BlsG1Mul
