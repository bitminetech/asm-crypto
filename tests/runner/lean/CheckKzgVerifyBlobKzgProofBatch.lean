import Proofs.KzgVerifyBlobKzgProofBatchEqual
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPrefix
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPrefix
import Proofs.KzgVerifyBlobKzgProofBatch.X86Prefix
import Proofs.KzgVerifyBlobKzgProofBatch.Examples
import Lean.Util.CollectAxioms
import Proofs.KzgVerifyBlobKzgProofBatch.SailClaimAudit

set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.kzg_verify_blob_kzg_proof_batch.equal,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.kzg_verify_blob_kzg_proof_batch.equal,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.ADX.kzg_verify_blob_kzg_proof_batch.equal,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.kzg_verify_blob_kzg_proof_batch.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.Kzg.VerifyBlobKzgProofBatch.SailClaimAudit.check ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.kzg_verify_blob_kzg_proof_batch.equal
  for name in #[``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Prefix.call,
      ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native.Prefix.call,
      ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native.Prefix.call,
      ``Crypto.Kzg.VerifyBlobKzgProofBatch.Examples.witnesses,
      ``Crypto.Kzg.VerifyBlobKzgProofBatch.Examples.grants] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"ENTRY PASS {name}: {toString axioms.toList}"
  for name in #[``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Call.realize,
      ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native.Scheduled.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
