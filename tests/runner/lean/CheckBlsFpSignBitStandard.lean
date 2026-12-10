import Proofs.BlsFpSignBit.ARMStandardEqual
import Proofs.BlsFpSignBit.RISCVStandardEqual
import Proofs.BlsFpSignBit.X86StandardEqual
import Proofs.BlsFpSignBit.X86ADXEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSignBit.ARM64.StandardCall.bls_fp_sign_bit_standard.requirements :=
  Crypto.BlsFpSignBit.ARM64.StandardCall.bls_fp_sign_bit_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSignBit.RISCV64.StandardCall.bls_fp_sign_bit_standard.requirements :=
  Crypto.BlsFpSignBit.RISCV64.StandardCall.bls_fp_sign_bit_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSignBit.X86_64.StandardCall.bls_fp_sign_bit_standard.requirements :=
  Crypto.BlsFpSignBit.X86_64.StandardCall.bls_fp_sign_bit_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpSignBit.X86_64.ADX.bls_fp_sign_bit_adx.requirements :=
  Crypto.BlsFpSignBit.X86_64.ADX.bls_fp_sign_bit_adx.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpSignBit.ARM64.StandardCall.bls_fp_sign_bit_standard.equal,
    ``Crypto.BlsFpSignBit.RISCV64.StandardCall.bls_fp_sign_bit_standard.equal,
    ``Crypto.BlsFpSignBit.X86_64.StandardCall.bls_fp_sign_bit_standard.equal,
    ``Crypto.BlsFpSignBit.X86_64.ADX.bls_fp_sign_bit_adx.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
