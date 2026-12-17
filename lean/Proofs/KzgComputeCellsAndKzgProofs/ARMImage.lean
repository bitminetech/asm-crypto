import Proofs.KzgComputeCells.ARMImage
import Proofs.KzgComputeCellsAndKzgProofs.ARMDelegation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def SameImage (rom : Region → Prop) (base : Word) (s u : State) : Prop :=
  ∀ r, Fixed rom base s r → ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p ∧ u.mem.perm p = s.mem.perm p

/-- The linker and loader supply only immutable code, literal pools and execution permissions.
The image predicates leave the workspace, stack contents and caller registers unconstrained. -/
structure LoadedImage (rom : Region → Prop) (base : Word) (s : State) : Prop where
  countAlign : (countAddress base).toNat % 8 = 0
  align : base.toNat % 4 = 0
  wrapper : (imageAt base .wrapper).CodeLoaded s.mem
  count : s.mem.read64 (countAddress base) = 4096
  parseImage : ∀ u, SameImage rom base s u →
    Crypto.Kzg.BlobToPoly.ARM64.ComputeCellsImage (parseBase base) u
  coeffImage : ∀ u, SameImage rom base s u →
    Crypto.Kzg.EvalToCoeff.ARM64.ComputeCellsImage (coeffBase base) u

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
