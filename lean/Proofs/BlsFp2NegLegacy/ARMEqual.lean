import Proofs.BlsFp2Neg.ARMEqual

namespace Crypto.BlsFp2NegLegacy.ARM64.bls_fp2_neg_legacy

theorem equal : Baseline.Stateless.Equal BlsFp2Neg.ARM64.specification.requirements :=
  BlsFp2Neg.ARM64.bls_fp2_neg.equal

#print axioms equal
end Crypto.BlsFp2NegLegacy.ARM64.bls_fp2_neg_legacy
