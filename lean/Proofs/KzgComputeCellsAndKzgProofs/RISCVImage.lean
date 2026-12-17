import Proofs.KzgComputeCells.RISCVImage
import Proofs.KzgComputeCellsAndKzgProofs.RISCVDelegation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def SameImage (rom : Region → Prop) (base : Addr) (s u : CPU) : Prop :=
  ∀ r, Fixed rom base s r → ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p ∧ u.mem.perm p = s.mem.perm p

/-- The linker and loader supply only immutable code, literal pools and execution permissions.
The image predicates leave the workspace, stack contents and caller registers unconstrained. -/
structure LoadedImage (rom : Region → Prop) (base : Addr) (s : CPU) : Prop where
  countAlign : (countAddress base).toNat % 8 = 0
  align : base.toNat % 2 = 0
  wrapper : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  executable : s.mem.canExec base (codeRegion base).bytes = true
  placement : Crypto.RISCV64.SailPort.ChunkCodePlacement riscvInstructions base s.mem
  count : s.mem.read64 (countAddress base) = 4096
  parseImage : ∀ u, SameImage rom base s u →
    Crypto.Kzg.BlobToPoly.RISCV64.ComputeCellsImage (parseBase base) u
  coeffImage : ∀ u, SameImage rom base s u →
    Crypto.Kzg.EvalToCoeff.RISCV64.ComputeCellsImage (coeffBase base) u

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
