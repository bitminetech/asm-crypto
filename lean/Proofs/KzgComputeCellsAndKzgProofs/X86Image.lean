import Proofs.KzgComputeCells.X86Image
import Proofs.KzgComputeCellsAndKzgProofs.X86Delegation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def SameImage (rom : Region → Prop) (profile : Profile) (base : Val) (s u : Cpu) : Prop :=
  ∀ r, Fixed rom profile base s r → ∀ p, r.Contains p → u.mem.read p = s.mem.read p

/-- The linker and loader supply only immutable code, literal pools and execution permissions.
The image predicates leave the workspace, stack contents and caller registers unconstrained. -/
structure LoadedImage (rom : Region → Prop) (profile : Profile) (base : Val) (authority : Crypto.Baseline.Authority) (s : Cpu) : Prop where
  countAlign : (countAddress base).toNat % 8 = 0
  wrapper : Crypto.X86_64.FieldReplay.loaded profile.bytes base s
  rights : Crypto.X86_64.Linked.CodeAuthority profile.bytes base authority
  count : s.mem.readSize .q (countAddress base) = 4096
  parseImage : ∀ u, SameImage rom profile base s u →
    Crypto.Kzg.BlobToPoly.X86_64.ComputeCellsImage (parseBase base) authority u
  coeffImage : ∀ u, SameImage rom profile base s u →
    Crypto.Kzg.EvalToCoeff.X86_64.ComputeCellsImage profile.coeff (coeffBase base) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict authority (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u)) u
  coeffFft : ∀ u, SameImage rom profile base s u →
    Crypto.Kzg.EvalToCoeff.X86_64.ComputeCellsFft profile.coeff (coeffBase base) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict authority (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u)) u

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
