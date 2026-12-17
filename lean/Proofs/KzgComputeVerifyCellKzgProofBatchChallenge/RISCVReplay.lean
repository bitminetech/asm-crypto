import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVFragments
import Proofs.KzgFrInverse.RISCVEntry

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Images Replay Loaded checkFragment fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Kzg.FrInverse.RISCV64 (run)

def images (base : Addr) : Images Unit :=
  {referenceImages with address := fun _ => base}

theorem relocate (base : Addr) (off : Nat) (ops : List Op) :
    checkFragment (images base) () off ops = checkFragment referenceImages () off ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons op tail ih =>
    rw [checkFragment,checkFragment,ih]
    rfl

theorem execute_eq (ops : List Op) (s : CPU) : execute ops s = run ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

theorem straight {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (check : checkFragment referenceImages () off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : Loaded (images base) s.mem)
    (entry : CodeGrants riscvInstructions base s)
    (data : DataGrants ops s) :
    Replay (images base) s (observations ops s) (run ops s) := by
  rw [← execute_eq]
  exact fragment_replay ((relocate base off ops).trans check) pc code entry data

#print axioms straight
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
