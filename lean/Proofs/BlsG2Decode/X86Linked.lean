import Proofs.BlsG2Decode.X86Image
import Proofs.BlsG1Uncompress.X86WrapperFamily

set_option maxRecDepth 18000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG2Decode.Image (x86UncompressDelta x86SubgroupDelta)

def parserBase (base : Val) : Val := base + BitVec.ofInt 64 x86UncompressDelta
def subgroupBase (base : Val) : Val := base + BitVec.ofInt 64 x86SubgroupDelta

def wrapperFamily (adx : Bool) (base : Val) : Family Unit :=
  { BlsG1Uncompress.X86_64.wrapperFamily base with
    bytes := fun _ => bytes adx
    decoder := fun _ => decodeChunk }


theorem parser_target_same : Crypto.BlsG2Decode.Image.x86ADXUncompressDelta = x86UncompressDelta := rfl
theorem subgroup_target_same : Crypto.BlsG2Decode.Image.x86ADXSubgroupDelta = x86SubgroupDelta := rfl

#print axioms parser_target_same
#print axioms subgroup_target_same

end Crypto.BlsG2Decode.X86_64
