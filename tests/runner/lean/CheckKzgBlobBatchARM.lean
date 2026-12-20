import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcJoin
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCompact
import Proofs.KzgVerifyBlobKzgProofBatch.ARMContinue
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvalPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGate
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHashCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopAccess
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopState
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoops
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointArgs
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointEnter
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReject
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReplay
import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidation
import Lean.Util.CollectAxioms

-- Supporting execution and reference lemmas for blob batches.
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.amount_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Frame.buffer,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.challenge,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.stack_eq,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.through,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.HashStart.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.HashStart.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.HashStart.output,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.EvalStart.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.linked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.challenge,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.Start.evaluate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate.store_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.inputs,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.results,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.compact_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.passed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.all_sites,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.call_effect,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calls.call_replay,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.resources,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.point,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.rejected_placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.Gate.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.Gate.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.Exit.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.valid,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.borrow,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.aligned,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Args.invoke,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash.Site.value,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.keeps_image,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.frame,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.run,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.pair,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.placed,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.placed_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.placed_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.guard_state,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.back_state,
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
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse.Start.writes,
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
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate.Segment.writes,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.gate,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.gate_log,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.reported,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.rejected,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.return_events,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject.same_trace,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.checked,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.execute_test,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.execute_back,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.current,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.exit,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Guard.first,
    ``Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops.Back.rows]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
