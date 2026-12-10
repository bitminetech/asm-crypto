import Proofs.BlsFpSqrt.X86StandardEqual
namespace Crypto.BlsFpSqrt.X86_64.Standard.StandardCall.bls_fp_sqrt
def requirements := Crypto.BlsFpSqrt.X86_64.Standard.bls_fp_sqrt.requirements false
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.BlsFpSqrt.X86_64.Standard.bls_fp_sqrt.equal false
end Crypto.BlsFpSqrt.X86_64.Standard.StandardCall.bls_fp_sqrt
namespace Crypto.BlsFpSqrt.X86_64.Standard.ADX.bls_fp_sqrt
def requirements := Crypto.BlsFpSqrt.X86_64.Standard.bls_fp_sqrt.requirements true
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.BlsFpSqrt.X86_64.Standard.bls_fp_sqrt.equal true
end Crypto.BlsFpSqrt.X86_64.Standard.ADX.bls_fp_sqrt
