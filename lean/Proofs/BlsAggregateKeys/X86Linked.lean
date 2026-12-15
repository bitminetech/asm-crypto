import Proofs.BlsAggregateKeys.X86MoveTrace
import Proofs.BlsAggregateKeys.X86Saved
import Proofs.BlsKeyValidatePoint.X86Serial
import Proofs.BlsG1AddAffine.X86Ambient
import Proofs.BlsG1AddAffine.X86ADXAmbient

set_option maxRecDepth 24000

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay sumFamily)

def validateBase (base : Val) := Child.validate.receiver base
def addBase (base : Val) := Child.add.receiver base

abbrev AddImage : Bool → Type
  | true => BlsG1AddAffine.X86_64.ADX.Image
  | false => BlsG1AddAffine.X86_64.Image

def addFamily (adx : Bool) (base : Val) : Family (AddImage adx) := by
  cases adx
  · exact BlsG1AddAffine.X86_64.family base
  · exact BlsG1AddAffine.X86_64.ADX.family base

abbrev LinkedImage (adx : Bool) :=
  Unit ⊕ BlsKeyValidatePoint.X86_64.LinkedImage adx ⊕ AddImage adx

def family (adx : Bool) (base : Val) : Family (LinkedImage adx) :=
  sumFamily (mainFamily base) (sumFamily (BlsKeyValidatePoint.X86_64.family adx (validateBase base))
    (addFamily adx (addBase base)))

variable {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}

theorem embed_main (path : LinkedReplay (mainFamily base) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  path.sumLeft _

theorem embed_validate
    (path : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (validateBase base)) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  (path.sumLeft _).sumRight _

theorem embed_add (path : LinkedReplay (addFamily adx (addBase base)) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  (path.sumRight _).sumRight _

end Crypto.BlsAggregateKeys.X86_64
