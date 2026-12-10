import Proofs.BlsG1AddSelectEqual

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1AddSelect.ARM64.bls_g1_add_select.requirements :=
  Crypto.BlsG1AddSelect.ARM64.bls_g1_add_select.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1AddSelect.X86_64.bls_g1_add_select.requirements :=
  Crypto.BlsG1AddSelect.X86_64.bls_g1_add_select.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1AddSelect.RISCV64.bls_g1_add_select.requirements :=
  Crypto.BlsG1AddSelect.RISCV64.bls_g1_add_select.equal
