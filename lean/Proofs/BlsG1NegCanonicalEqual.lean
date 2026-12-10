import Proofs.BlsG1Neg.ARM64ActualEqual
import Proofs.BlsG1Neg.X86ActualEqual
import Proofs.BlsG1Neg.RISCV64ActualEqual

namespace Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg
def requirements := Crypto.BlsG1Neg.X86Profiles.bls_g1_neg.requirements false
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.BlsG1Neg.X86Profiles.bls_g1_neg.equal false
end Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg

namespace Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg
def requirements := Crypto.BlsG1Neg.X86Profiles.bls_g1_neg.requirements true
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.BlsG1Neg.X86Profiles.bls_g1_neg.equal true
end Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg
