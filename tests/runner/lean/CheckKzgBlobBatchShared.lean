import Proofs.KzgVerifyBlobKzgProofBatch.BlobRow
import Proofs.KzgVerifyBlobKzgProofBatch.Coordinates
import Proofs.KzgVerifyBlobKzgProofBatch.Dispatch
import Proofs.KzgVerifyBlobKzgProofBatch.Evaluation
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgVerifyBlobKzgProofBatch.HashBuffers
import Proofs.KzgVerifyBlobKzgProofBatch.Linear
import Proofs.KzgVerifyBlobKzgProofBatch.Loops
import Proofs.KzgVerifyBlobKzgProofBatch.Packet
import Proofs.KzgVerifyBlobKzgProofBatch.ParseResult
import Proofs.KzgVerifyBlobKzgProofBatch.PointResult
import Proofs.KzgVerifyBlobKzgProofBatch.PointRow
import Proofs.KzgVerifyBlobKzgProofBatch.Scalars
import Proofs.KzgVerifyBlobKzgProofBatch.Validation
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.source_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Valid.slice,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Valid.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Valid.disjoint,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Valid.work,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Valid.before,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.temp_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.scalar_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.z_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.y_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch.extract,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch.destination,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Valid.evaluation_layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Inputs.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Check.nonzero,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Rejected.status,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Failed.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Ready.alignment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Ready.buffers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Data.source_bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Data.commit_bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Linear.regions,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Linear.ready,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Linear.contained,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Linear.Stored.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Linear.Stored.arrays,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Linear.Stored.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.increment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.terms_size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.linear_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.pairing_frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Packet.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Packet.verdict_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Packet.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Parsed.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Parsed.failure,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.failure,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.success,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.source_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.output_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.Valid.source_info,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.Valid.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.Valid.disjoint,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.Valid.earlier,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.PointRow.Valid.other,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.read_encode,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.decoded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.serialized,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.multiplied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.scalar_for_generator,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.first_power,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.step_power,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.power_array,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.product_at,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.difference_at,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.bad_commitment,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.bad_blob,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.bad_proof,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.accepted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.aligned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.reject,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.finished]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
