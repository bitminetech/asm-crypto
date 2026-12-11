import Proofs.BlsFpFromBytes64.X86Equal

namespace Crypto.BlsFpFromBytes64.X86_64.ADX.bls_fp_from_bytes64

def requirements : Crypto.Baseline.Stateless.Requirements := (specification .adx).requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := equal_profile .adx

#print axioms equal

end Crypto.BlsFpFromBytes64.X86_64.ADX.bls_fp_from_bytes64
