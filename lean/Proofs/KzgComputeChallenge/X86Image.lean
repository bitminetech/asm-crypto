import Proofs.KzgComputeChallenge.X86Delegation
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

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

end Crypto.Kzg.ComputeChallenge.X86_64
