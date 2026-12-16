import Proofs.KzgQuotientInDomain.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardAmbient

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Images checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)

def imagesAt (entry : CPU) : Images Unit :=
  { referenceImages with address := fun _ => entry.pc }

theorem fragment (entry : CPU) (off : Nat) (ops : List Op)
    (ok : checkFragment referenceImages () off ops = true) :
    checkFragment (imagesAt entry) () off ops = true := by
  induction ops generalizing off with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkFragment,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,ih _ ok.2⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
