import Proofs.KzgVerifyBlobKzgProofBatch.Addition
import Proofs.KzgVerifyBlobKzgProofBatch.BlobRow
import Proofs.KzgVerifyBlobKzgProofBatch.Columns
import Proofs.KzgVerifyBlobKzgProofBatch.Coordinates
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceLayout
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceProgress
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceStep
import Proofs.KzgVerifyBlobKzgProofBatch.Dispatch
import Proofs.KzgVerifyBlobKzgProofBatch.Evaluation
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgVerifyBlobKzgProofBatch.GeneratorFrame
import Proofs.KzgVerifyBlobKzgProofBatch.HashBuffers
import Proofs.KzgVerifyBlobKzgProofBatch.Linear
import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame
import Proofs.KzgVerifyBlobKzgProofBatch.LinearHeader
import Proofs.KzgVerifyBlobKzgProofBatch.LinearTransfer
import Proofs.KzgVerifyBlobKzgProofBatch.Loops
import Proofs.KzgVerifyBlobKzgProofBatch.NativePacket
import Proofs.KzgVerifyBlobKzgProofBatch.NativeTerms
import Proofs.KzgVerifyBlobKzgProofBatch.Packet
import Proofs.KzgVerifyBlobKzgProofBatch.ParseResult
import Proofs.KzgVerifyBlobKzgProofBatch.PointResult
import Proofs.KzgVerifyBlobKzgProofBatch.PointRow
import Proofs.KzgVerifyBlobKzgProofBatch.PowerProgress
import Proofs.KzgVerifyBlobKzgProofBatch.ProductProgress
import Proofs.KzgVerifyBlobKzgProofBatch.ProjectiveBuckets
import Proofs.KzgVerifyBlobKzgProofBatch.ProjectiveSum
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue
import Proofs.KzgVerifyBlobKzgProofBatch.RowHeader
import Proofs.KzgVerifyBlobKzgProofBatch.RowInvariant
import Proofs.KzgVerifyBlobKzgProofBatch.RowOutcome
import Proofs.KzgVerifyBlobKzgProofBatch.RowStep
import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.KzgVerifyBlobKzgProofBatch.Scalars
import Proofs.KzgVerifyBlobKzgProofBatch.Transcript
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptCopy
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptDomain
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptEntry
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptFrame
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptPrefix
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptRow
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptScalar
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptStep
import Proofs.KzgVerifyBlobKzgProofBatch.Validation
import Proofs.KzgVerifyBlobKzgProofBatch.ValidationInput
import Proofs.KzgVerifyBlobKzgProofBatch.WeightInputs
import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant
import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout
import Proofs.KzgVerifyBlobKzgProofBatch.WeightOperands
import Proofs.KzgVerifyBlobKzgProofBatch.WeightSeed
import Proofs.KzgVerifyBlobKzgProofBatch.Weighted
import Proofs.KzgVerifyBlobKzgProofBatch.Weights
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
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Column.usable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Column.apart,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Column.early,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Column.point_output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Column.scalar_output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Column.proof_slot,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Stored.keep,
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
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.header,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.header_push,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Header.then_writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Header.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Values.last,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Values.previous,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Values.Correct.collect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Rows.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Rows.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Rows.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Checked.outcome,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.unique,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Current.lt,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Current.outcome,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Current.cannot_step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Current.synchronized,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Limited.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Limited.column,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Limited.previous,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Preserves.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ThroughEval.operands,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ThroughEval.previous,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ThroughEval.values,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ThroughEval.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.poly,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.other,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.previous,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.scalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.BlobRow.Writes.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Layout.inside,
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
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Prefix.finished,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Buffers.Valid.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Buffers.Valid.blob,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Buffers.Valid.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Buffers.Valid.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Buffers.Valid.failed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.record_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.scalar_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.rows_length,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.row_at,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.input,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Record.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Writes.join,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Writes.before,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Writes.rows,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Writes.span,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.offset,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Written.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.read_span,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Written.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Written.size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Written.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Written.complete,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Written.digest,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Piece.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Converted.piece,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Turn.recorded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Progress.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.source_usable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.scalar_usable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.limbs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.converted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Converted.before,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.dest_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.usable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.apart,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.copied,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.moved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Turn.of_calls,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.cursor_next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.proof_end,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.cursor_done,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Progress.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.initialized,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Constants.preserved,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.Constants.values,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.fixed_size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.fixed_byte,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.payload,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.metadata,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.begin_loop,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.layout,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.random_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.digest_base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.hash_keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.field_keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Write.before,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.one,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.power_mul,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.next,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.operands,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.products_size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Powers.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Powers.operand,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Products.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Products.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.shifted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.previous,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.z_input,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.operands,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.inside,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Arguments.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Progress.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Products.args,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.base,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.scalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.room,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.usable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.separate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.random_usable,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.random_free,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.keep_rows,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.keep_random,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.keep_cell,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Powers.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Powers.linear,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Products.linear,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.First.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Invariant.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Invariant.step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Invariant.bound,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Literal.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Literal.free,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Literal.seed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Literal.copy,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Frame.of_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Frame.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Frame.columns,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Frame.scalar,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Powers.preserve,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Products.preserve,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Output.preserve,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.proof_terms,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Powers.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Products.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.first_iff,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.same_scalars,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.store_headers,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.work_address,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Header.filled,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.header_range,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Header.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.prepare,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.point_view,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Inputs.restrict,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Output.restore,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Before.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.Before.result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.After.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Frame.from_linear,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.destination,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.points,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Frame.trans,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Frame.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Frame.from_write,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Progress.start,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Frame.sums,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Progress.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Progress.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Progress.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.commitments,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Progress.finish,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Sums.agree,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.NativePacket.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.NativePacket.verdict_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.NativePacket.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.native_size,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Weights.native_result,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.identity,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.insert,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.buckets,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.running,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.shifted,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.accumulated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.exact_acc,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.combine_matches,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.deltas,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.factor,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Projective.agree,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Progress.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Current.keep,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Current.operands,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Current.negated,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Current.canonical,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Current.multiply,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Current.add,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Addition.Inputs.space,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.install_frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Generator.of_install,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.Differences.Generator.result]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
