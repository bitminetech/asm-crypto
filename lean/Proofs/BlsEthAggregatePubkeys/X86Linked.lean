import Proofs.BlsEthAggregatePubkeys.X86Calls
import Proofs.BlsAggregateKeys.X86Equal
import Proofs.BlsG1Compress.X86Equal
import Proofs.BlsG1Compress.X86ADXEqual

set_option maxRecDepth 24000

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay sumFamily)

def aggregateBase (base : Val) := Child.aggregate.receiver base
def compressBase (base : Val) := Child.compress.receiver base

abbrev CompressImage : Bool → Type
  | true => BlsG1Compress.X86_64.ADX.Image
  | false => BlsG1Compress.X86_64.Image

def compressFamily (adx : Bool) (base : Val) (affine : Cpu) : Family (CompressImage adx) := by
  cases adx
  · exact BlsG1Compress.X86_64.linked base affine
  · exact BlsG1Compress.X86_64.ADX.linked base affine

abbrev LinkedImage (adx : Bool) :=
  Unit ⊕ BlsAggregateKeys.X86_64.LinkedImage adx ⊕ CompressImage adx

def family (adx : Bool) (base : Val) (affine : Cpu) : Family (LinkedImage adx) :=
  sumFamily (mainFamily base) (sumFamily (BlsAggregateKeys.X86_64.family adx (aggregateBase base))
    (compressFamily adx (compressBase base) affine))

variable {affine : Cpu} {adx : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}

theorem embed_main (path : LinkedReplay (mainFamily base) rights s events t) :
    LinkedReplay (family adx base affine) rights s events t :=
  path.sumLeft _

theorem embed_aggregate
    (path : LinkedReplay (BlsAggregateKeys.X86_64.family adx (aggregateBase base)) rights s events t) :
    LinkedReplay (family adx base affine) rights s events t :=
  (path.sumLeft _).sumRight _

theorem embed_compress (path : LinkedReplay (compressFamily adx (compressBase base) affine) rights s events t) :
    LinkedReplay (family adx base affine) rights s events t :=
  (path.sumRight _).sumRight _

end Crypto.BlsEthAggregatePubkeys.X86_64
