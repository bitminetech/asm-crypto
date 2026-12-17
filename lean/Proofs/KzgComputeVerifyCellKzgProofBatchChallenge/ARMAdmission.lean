import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMResponse
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : State} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
open Crypto.Kzg.BlobToPoly.ARM64 (ComputeCellsImage fixedRegions)

structure ParserImage (fixed : Region → Prop) (base : Address) (u : State) : Prop where
  image : ComputeCellsImage (CallSite.parse.target base) u
  literal : u.mem.read64 (countLiteral base).base = 64#64
  aligned : (countLiteral base).base.toNat % 8 = 0
  immutable : ∀ r ∈ fixedRegions (CallSite.parse.target base) u, fixed r

def Installed (fixed : Region → Prop) (base : Address) (u : State) : Iteration → Prop
  | .commit => ValidatorImage fixed (CallSite.validate.target base) u
  | .proof => ValidatorImage fixed (CallSite.proof.target base) u
  | .cell => ParserImage fixed base u

def Admitted (b : Buffers) (q : Request) (stk : Region) (fixed : Region → Prop)
    (base : Address) (u : State) : (j : Iteration) → Fin (j.size q) → Prop
  | .commit, i => PointEntry b q (.commitment i) stk fixed (CallSite.validate.target base) u
  | .proof, i => PointEntry b q (.proof i) stk fixed (CallSite.proof.target base) u
  | .cell, i => ParseEntry b q i stk fixed (CallSite.parse.target base) u

theorem Pending.admission (h : Pending base b q j i.val v)
    (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    (images : j.Installed fixed base u) (rights : AccessRights b (stack s) fixed u)
    (live : v.status = .Running)
    (ret : (j.site.call.link base).toNat % 4 = 0) :
    j.Admitted b q (stack s) fixed base u i := by
  cases j with
  | commit =>
    exact l.point a h.work (.commitment i) h.args.1 h.args.2 images rights live ret
  | proof =>
    exact l.point a h.work (.proof i) h.args.1 h.args.2 images rights live ret
  | cell =>
    change ParserImage fixed base u at images
    exact l.parser a h.work i h.args.1 h.args.2.1 h.args.2.2 images.image images.literal
      images.aligned rights ret live images.immutable

#print axioms Pending.admission
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
