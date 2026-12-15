import Proofs.BlsKeyCacheFill.X86Round
import Proofs.BlsKeyValidatePoint.X86Serial

set_option maxRecDepth 24000

namespace Crypto.BlsKeyCacheFill.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay sumFamily)

def validateBase (base : Val) := Child.validate.receiver base

abbrev LinkedImage (adx : Bool) :=
  Unit ⊕ BlsKeyValidatePoint.X86_64.LinkedImage adx

def family (adx : Bool) (base : Val) : Family (LinkedImage adx) :=
  sumFamily (mainFamily base) (BlsKeyValidatePoint.X86_64.family adx (validateBase base))

variable {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}

theorem embed_main (path : LinkedReplay (mainFamily base) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  path.sumLeft _

theorem embed_validate
    (path : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (validateBase base)) rights s events t) :
    LinkedReplay (family adx base) rights s events t :=
  path.sumRight _

end Crypto.BlsKeyCacheFill.X86_64
