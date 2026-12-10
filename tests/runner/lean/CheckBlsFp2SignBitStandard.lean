import Proofs.BlsFp2SignBit.ARMStandardEqual
import Proofs.BlsFp2SignBit.RISCVStandardEqual
import Proofs.BlsFp2SignBit.X86StandardEqual
import Proofs.BlsFp2SignBit.X86ADXEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFp2SignBit.ARM64.StandardCall.bls_fp2_sign_bit.requirements :=
  Crypto.BlsFp2SignBit.ARM64.StandardCall.bls_fp2_sign_bit.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFp2SignBit.RISCV64.StandardCall.bls_fp2_sign_bit.requirements :=
  Crypto.BlsFp2SignBit.RISCV64.StandardCall.bls_fp2_sign_bit.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFp2SignBit.X86_64.StandardCall.bls_fp2_sign_bit.requirements :=
  Crypto.BlsFp2SignBit.X86_64.StandardCall.bls_fp2_sign_bit.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFp2SignBit.X86_64.ADX.bls_fp2_sign_bit.requirements :=
  Crypto.BlsFp2SignBit.X86_64.ADX.bls_fp2_sign_bit.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2SignBit.ARM64.StandardCall.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.RISCV64.StandardCall.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.X86_64.StandardCall.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.X86_64.ADX.bls_fp2_sign_bit.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
