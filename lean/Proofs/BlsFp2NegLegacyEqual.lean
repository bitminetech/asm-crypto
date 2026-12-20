import Proofs.BlsFp2NegLegacy.ARMEqual
import Proofs.BlsFp2NegLegacy.X86Equal
import Proofs.BlsFp2NegLegacy.RISCVEqual
import Reference.BlsFp2NegStandard

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE)

namespace Crypto.BlsFp2NegLegacy

theorem ethlib_agreement (a : Element)
    (low : ofLE a.c0 < modulus) (high : ofLE a.c1 < modulus) :
    BlsFp2Neg.reference a = BlsFp2NegStandard.ethlibReference a :=
  BlsFp2NegStandard.reference_eq_ethlib a low high

#print axioms ethlib_agreement
end Crypto.BlsFp2NegLegacy
