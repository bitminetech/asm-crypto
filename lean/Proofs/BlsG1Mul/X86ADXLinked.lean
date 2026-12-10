import Proofs.BlsG1Mul.NativeLayout
import Proofs.P256PointMul.X86Linked
import Proofs.BlsG1Add.X86ADXLinked
import Proofs.BlsG1Double.X86ADXLinked

set_option autoImplicit false
namespace Crypto.BlsG1Mul.Standard.X86_64.ADX

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (Family LinkedReplay)

def addBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.x86ADXAddDelta
def doubleBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.x86ADXDoubleDelta

inductive Image where
  | main
  | add (child : Crypto.BlsG1Add.Standard.X86_64.ADX.Image)
  | double (child : Crypto.BlsG1Double.Standard.X86_64.ADX.Image)

def family (base : Val) : Family Image where
  bytes
    | .main => Crypto.BlsG1MulProfileImage.x86ADXInstructions
    | .add child => (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).bytes child
    | .double child => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).bytes child
  address
    | .main => base
    | .add child => (Crypto.BlsG1Add.Standard.X86_64.ADX.family (addBase base)).address child
    | .double child => (Crypto.BlsG1Double.Standard.X86_64.ADX.family (doubleBase base)).address child
  decoder
    | .main => Crypto.P256.PointMul.X86_64.decodeChunk
    | .add child => (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).decoder child
    | .double child => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).decoder child
  form
    | .main => (Crypto.P256.PointMul.X86_64.family 0).form .main
    | .add child => (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).form child
    | .double child => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).form child
  observes
    | .main => (Crypto.P256.PointMul.X86_64.family 0).observes .main
    | .add child => (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).observes child
    | .double child => (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).observes child
  observes_overlay := by
    intro r s mem op
    cases r with
    | main => exact (Crypto.P256.PointMul.X86_64.family 0).observes_overlay .main s mem op
    | add child => exact (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).observes_overlay child s mem op
    | double child => exact (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).observes_overlay child s mem op
  memory_effect := by
    intro r op form s other data live observed reads
    cases r with
    | main => exact (Crypto.P256.PointMul.X86_64.family 0).memory_effect form s other data live observed reads
    | add => exact (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).memory_effect form s other data live observed reads
    | double => exact (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).memory_effect form s other data live observed reads
  platform := by
    intro r op form s live
    cases r with
    | main => exact (Crypto.P256.PointMul.X86_64.family 0).platform form s live
    | add => exact (Crypto.BlsG1Add.Standard.X86_64.ADX.family 0).platform form s live
    | double => exact (Crypto.BlsG1Double.Standard.X86_64.ADX.family 0).platform form s live

theorem embed_add {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family (addBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base) (r := .add image) live fetched form seen grants ih

theorem embed_double {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (Crypto.BlsG1Double.Standard.X86_64.ADX.family (doubleBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base) (r := .double image) live fetched form seen grants ih

#print axioms embed_add
#print axioms embed_double
end Crypto.BlsG1Mul.Standard.X86_64.ADX
