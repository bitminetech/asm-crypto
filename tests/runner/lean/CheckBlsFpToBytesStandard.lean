import Proofs.BlsFpToBytes.ARMStandardEqual
import Proofs.BlsFpToBytes.RISCVStandardEqual
import Proofs.BlsFpToBytes.X86StandardEqual
import Proofs.BlsFpToBytes.X86ADXEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpToBytes.ARM64.StandardCall.bls_fp_to_bytes.requirements :=
  Crypto.BlsFpToBytes.ARM64.StandardCall.bls_fp_to_bytes.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpToBytes.RISCV64.StandardCall.bls_fp_to_bytes.requirements :=
  Crypto.BlsFpToBytes.RISCV64.StandardCall.bls_fp_to_bytes.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpToBytes.X86_64.StandardCall.bls_fp_to_bytes.requirements :=
  Crypto.BlsFpToBytes.X86_64.StandardCall.bls_fp_to_bytes.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpToBytes.X86_64.ADX.bls_fp_to_bytes.requirements :=
  Crypto.BlsFpToBytes.X86_64.ADX.bls_fp_to_bytes.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpToBytes.ARM64.StandardCall.bls_fp_to_bytes.equal,
    ``Crypto.BlsFpToBytes.RISCV64.StandardCall.bls_fp_to_bytes.equal,
    ``Crypto.BlsFpToBytes.X86_64.StandardCall.bls_fp_to_bytes.equal,
    ``Crypto.BlsFpToBytes.X86_64.ADX.bls_fp_to_bytes.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
