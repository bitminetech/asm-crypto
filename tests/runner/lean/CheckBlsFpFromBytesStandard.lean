import Proofs.BlsFpFromBytes.ARMStandardEqual
import Proofs.BlsFpFromBytes.X86StandardEqual
import Proofs.BlsFpFromBytes.X86ADXStandardEqual
import Proofs.BlsFpFromBytes.RISCVStandardEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpFromBytes.StandardARM64.bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardARM64.bls_fp_from_bytes_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpFromBytes.StandardX86_64.bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardX86_64.bls_fp_from_bytes_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpFromBytes.StandardADXX86_64.bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardADXX86_64.bls_fp_from_bytes_standard.equal
example : Crypto.Baseline.Stateless.Equal Crypto.BlsFpFromBytes.StandardRISCV64.bls_fp_from_bytes_standard.requirements :=
  Crypto.BlsFpFromBytes.StandardRISCV64.bls_fp_from_bytes_standard.equal

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFpFromBytes.StandardARM64.bls_fp_from_bytes_standard.equal,
    ``Crypto.BlsFpFromBytes.StandardX86_64.bls_fp_from_bytes_standard.equal,
    ``Crypto.BlsFpFromBytes.StandardADXX86_64.bls_fp_from_bytes_standard.equal,
    ``Crypto.BlsFpFromBytes.StandardRISCV64.bls_fp_from_bytes_standard.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsFpFromBytes.StandardRISCV64.bls_fp_from_bytes_standard.equal
