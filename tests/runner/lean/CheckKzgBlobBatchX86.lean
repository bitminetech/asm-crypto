import Proofs.KzgVerifyBlobKzgProofBatch.X86Dispatch
import Proofs.KzgVerifyBlobKzgProofBatch.X86FailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.X86Loops
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseCall
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseSite
import Proofs.KzgVerifyBlobKzgProofBatch.X86Placed
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointArgs
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointCall
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointEnter
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointPair
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointResult
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointSite
import Proofs.KzgVerifyBlobKzgProofBatch.X86Reject
import Proofs.KzgVerifyBlobKzgProofBatch.X86RejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.X86Replay
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calls.all_sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calls.call_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calls.call_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.rejected_placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.branch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.increased,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Start.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Entry.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Entry.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.replay_sequence,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Segment.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Segment.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Entry.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate.Entry.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.gate_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.return_events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.execute_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops.execute_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block.classify,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block.replay_sequence]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
