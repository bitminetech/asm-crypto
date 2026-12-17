import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Response
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : Cpu} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {adx : Bool} {auth : Authority}
open Crypto.Kzg.BlobToPoly.X86_64 (ComputeCellsImage fixedRegions linkArea)

structure ParserImage (fixed : Region → Prop) (base : Address) (auth : Authority) (u : Cpu) : Prop where
  image : ComputeCellsImage (CallSite.parse.target base) auth u
  literal : (byteView u.mem).read64 (countLiteral base).base = 64#64
  aligned : (countLiteral base).base.toNat % 8 = 0
  immutable : ∀ r ∈ fixedRegions (CallSite.parse.target base) u, fixed r ∨ r = linkArea u

def Installed (fixed : Region → Prop) (base : Address) (adx : Bool) (auth : Authority) (u : Cpu) : Iteration → Prop
  | .commit => ValidatorImage fixed (CallSite.validate.target base) adx auth u
  | .proof => ValidatorImage fixed (CallSite.proof.target base) adx auth u
  | .cell => ParserImage fixed base auth u

def Admitted (b : Buffers) (q : Request) (stk : Region) (fixed : Region → Prop)
    (base : Address) (adx : Bool) (auth : Authority) (u : Cpu) : (j : Iteration) → Fin (j.size q) → Prop
  | .commit, i => PointEntry b q (.commitment i) stk fixed (CallSite.validate.target base) adx auth u
  | .proof, i => PointEntry b q (.proof i) stk fixed (CallSite.proof.target base) adx auth u
  | .cell, i => ParseEntry b q i stk fixed (CallSite.parse.target base) auth u

theorem Pending.admission (h : Pending base b q j i.val v)
    (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    (images : j.Installed fixed base adx auth u) (rights : AccessRights b (stack s) fixed auth)
    (ret : canonical (j.site.call.link base) = true) :
    j.Admitted b q (stack s) fixed base adx auth u i := by
  cases j with
  | commit =>
    exact l.point a h.work (.commitment i) h.args.1 h.args.2 images rights ret
  | proof =>
    exact l.point a h.work (.proof i) h.args.1 h.args.2 images rights ret
  | cell =>
    change ParserImage fixed base auth u at images
    exact l.parser a h.work i h.args.1 h.args.2.1 h.args.2.2 images.image images.literal
      images.aligned rights ret images.immutable

#print axioms Pending.admission
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
