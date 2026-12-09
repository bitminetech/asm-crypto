import Proofs.BlsFpMul.ARMStandardEqual
import Proofs.BlsFpMul.RISCVStandardEqual
import Proofs.BlsFpMul.X86StandardEqual
import Proofs.BlsFpMul.X86ADXEqual

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpMul.ARM64.StandardCall.bls_fp_mul_standard.requirements :=
  Crypto.BlsFpMul.ARM64.StandardCall.bls_fp_mul_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpMul.RISCV64.StandardCall.bls_fp_mul_standard.requirements :=
  Crypto.BlsFpMul.RISCV64.StandardCall.bls_fp_mul_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpMul.X86_64.StandardCall.bls_fp_mul_standard.requirements :=
  Crypto.BlsFpMul.X86_64.StandardCall.bls_fp_mul_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpMul.X86_64.ADX.bls_fp_mul_standard.requirements :=
  Crypto.BlsFpMul.X86_64.ADX.bls_fp_mul_standard.equal
