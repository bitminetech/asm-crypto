import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoops
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointArgs
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointResult
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReject
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReplay
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls.all_sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls.call_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls.call_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.rejected_placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.branch,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.advance,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.answer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Entry.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Entry.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse.Entry.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Placed.keeps_code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Placed.fragment_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.sequence,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointArgs.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.enter,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Start.bytes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Segment.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Segment.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Entry.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate.Entry.same,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.gate_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.return_events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.fetch_loaded,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Replay.append,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.CodeLoadedAt.after_step,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Replay.keeps_code,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.fragment_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.execute_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops.execute_back]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
