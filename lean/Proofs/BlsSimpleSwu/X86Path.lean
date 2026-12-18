import Proofs.BlsSimpleSwu.X86Write
import Proofs.BlsG2Uncompress.X86ImageEqual
import Proofs.BlsSwuG.X86Paired
import Proofs.BlsSwuG.X86Schedule
import Proofs.BlsFp2Inverse.X86Paired
import Proofs.BlsFpAdd.X86Equal
import Proofs.BlsFp2Sgn0.X86Equal
import Proofs.BlsFp2Sgn0.X86ADXEqual

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def scalarFamily (base : Val) : Family BlsFp2AddStandard.X86_64.ImageId :=
  { BlsFp2AddStandard.X86_64.family false base with
    bytes := fun _ => BlsFpAdd.x86Instructions
    address := fun _ => base }

theorem scalar_linked {ops : List Instr}
    (run : Crypto.P256.ModAdd.X86_64.Replay BlsFpAdd.x86Instructions base ra s ops ev t) :
    LinkedReplay (scalarFamily base) ra s ev t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step (family := scalarFamily base) (r := .add) live fetched (.add form) seen grants ih

inductive Piece (fast : Bool) (base : Val) : {ι : Type} → Family ι → Prop where
  | wrapper : Piece fast base (profileWrapperFamily fast base)
  | square : Piece fast base (BlsFp2SquareStandard.X86_64.family fast (CallSite.squareU.target fast base))
  | mul : Piece fast base (BlsFp2MulStandard.X86_64.family fast (CallSite.scale.target fast base))
  | add : Piece fast base (BlsFp2AddStandard.X86_64.family fast (CallSite.denom.target fast base))
  | inverse : Piece fast base (BlsFp2Inverse.X86_64.family fast (CallSite.invZA.target fast base))
  | scalar : Piece fast base (scalarFamily (CallSite.plusOne.target fast base))
  | neg : Piece fast base (BlsG2Uncompress.X86_64.negFamily (CallSite.negB.target fast base))
  | root : Piece fast base (@BlsFp2Sqrt.X86_64.family ⟨fast⟩ (CallSite.rootOne.target fast base))
  | sign (slow : fast = false) : Piece fast base (BlsFp2Sgn0.X86_64.family (CallSite.signU.target fast base))
  | signADX (quick : fast = true) : Piece fast base (BlsFp2Sgn0.X86_64.ADX.family (CallSite.signU.target fast base))

inductive Path (fast : Bool) (base : Val) (ra : Authority) : Cpu → List Event → Cpu → Prop where
  | linked {ι : Type} {f : Family ι} {s t : Cpu} {ev : List Event}
      (part : Piece fast base f) (path : LinkedReplay f ra s ev t) : Path fast base ra s ev t
  | curve {r : Authority} {s t : Cpu} {ev : List Event}
      (pc : s.rip = CallSite.curveOne.target fast base) (rights : Subset r ra)
      (path : @BlsSwuG.X86_64.Path ⟨fast⟩ s r s ev t) : Path fast base ra s ev t
  | append {s t u : Cpu} {e f : List Event}
      (before : Path fast base ra s e t) (after : Path fast base ra t f u) :
      Path fast base ra s (e ++ f) u

theorem Path.wrapper (p : LinkedReplay (profileWrapperFamily fast base) ra s ev t) :
    Path fast base ra s ev t := .linked .wrapper p

#print axioms scalar_linked
#print axioms Path.wrapper

end Crypto.BlsSimpleSwu.X86_64
