import Proofs.KzgG1Lincomb.RISCVFragments
import Proofs.BlsG1Mul.RISCVStandardAmbient

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Images checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op)

def imagesAt (base : Crypto.RISCV64.Addr) : Images Unit :=
  { referenceImages with address := fun _ => base }

theorem fragment (base : Crypto.RISCV64.Addr) (off : Nat) (ops : List Op)
    (ok : checkFragment referenceImages () off ops = true) :
    checkFragment (imagesAt base) () off ops = true := by
  induction ops generalizing off with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkFragment,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,ih _ ok.2⟩

end Crypto.Kzg.G1Lincomb.RISCV64
