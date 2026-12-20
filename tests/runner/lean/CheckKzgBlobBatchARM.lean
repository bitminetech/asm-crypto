import Proofs.KzgVerifyBlobKzgProofBatch.ARMCompact
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoops
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReject
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReplay
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.compact_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.all_sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.call_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.call_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.rejected_placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.branch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Entry.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Entry.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.placed_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.sequence,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Segment.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Segment.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Entry.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Entry.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.gate_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.return_events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.execute_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.execute_back]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
