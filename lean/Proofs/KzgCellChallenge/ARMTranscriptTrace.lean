import Proofs.KzgCellChallenge.ARMCommitTrace
import Proofs.KzgCellChallenge.ARMRecordTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 12000 in
theorem transcript_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) :
    transcriptEvents a.cpu a.args.commitments.size a.args.entries.size =
      transcriptEvents b.cpu b.args.commitments.size b.args.entries.size := by
  let la := runDecoded prepare a.cpu
  let lb := runDecoded prepare b.cpu
  let ca := commitmentTurns a.args.commitments.size la
  let cb := commitmentTurns b.args.commitments.size lb
  let ea := runDecoded (test .commitments) ca
  let eb := runDecoded (test .commitments) cb
  let sa := runDecoded (RecordFragment.ops .begin) ea
  let sb := runDecoded (RecordFragment.ops .begin) eb
  let ra := recordTurns sa a.args.entries.size
  let rb := recordTurns sb b.args.entries.size
  have startA : WorkspaceStart a la := prep_serial a
  have startB : WorkspaceStart b lb := prep_serial b
  have front := prepare_public same
  have commits : commitmentLoopEvents la a.args.commitments.size = commitmentLoopEvents lb b.args.commitments.size := by
    rw [← same.commitmentCount]
    exact commitment_loop_public same startA startB _ (by omega)
  have commitL := commitments_prefix startA a.args.commitments.size (by omega)
  have commitR := commitments_prefix startB b.args.commitments.size (by omega)
  have cPC : ca.pc = cb.pc := commitL.pc.trans commitR.pc.symm
  have cSP : ca.sp = cb.sp := commitL.stack.trans ((congrArg (· - 96#64) same.stack).trans commitR.stack.symm)
  have cIndex : ca.readReg64 .x25 = cb.readReg64 .x25 :=
    commitL.index.trans ((congrArg (BitVec.ofNat 64) same.commitmentCount).trans commitR.index.symm)
  have cLimit : ca.readReg64 .x22 = cb.readReg64 .x22 :=
    commitL.limit.trans ((congrArg (BitVec.ofNat 64) same.commitmentCount).trans commitR.limit.symm)
  have exitCommit := guard_public .commitments ca cb cPC cSP cIndex cLimit
  have exitL := commitments_exit commitL
  have exitR := commitments_exit commitR
  have resetPC : ea.pc = eb.pc := exitL.1.trans exitR.1.symm
  have resetSP : ea.sp = eb.sp := exitL.2.2.2.1.trans (cSP.trans exitR.2.2.2.1.symm)
  have resetEvent (s : State) :
      decodedEvents (RecordFragment.ops .begin) s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] := rfl
  have reset : decodedEvents (RecordFragment.ops .begin) ea = decodedEvents (RecordFragment.ops .begin) eb := by
    rw [resetEvent, resetEvent, resetPC, resetSP]
  have loopL : RecordLoop a ca 0 sa := records_start commitL
  have loopR : RecordLoop b cb 0 sb := records_start commitR
  have records : recordLoopEvents sa a.args.entries.size = recordLoopEvents sb b.args.entries.size := by
    rw [← same.cellCount]
    exact record_loop_public same loopL loopR _ (by omega)
  have fullL := records_prefix loopL a.args.entries.size (by omega)
  have fullR := records_prefix loopR b.args.entries.size (by omega)
  have rPC : ra.pc = rb.pc := fullL.pc.trans fullR.pc.symm
  have rSP : ra.sp = rb.sp := fullL.stack.trans ((congrArg (· - 96#64) same.stack).trans fullR.stack.symm)
  have rIndex : ra.readReg64 .x25 = rb.readReg64 .x25 :=
    fullL.index.trans ((congrArg (BitVec.ofNat 64) same.cellCount).trans fullR.index.symm)
  have rLimit : ra.readReg64 .x23 = rb.readReg64 .x23 :=
    fullL.count.trans ((congrArg (BitVec.ofNat 64) same.cellCount).trans fullR.count.symm)
  have done := guard_public .cells ra rb rPC rSP rIndex rLimit
  change decodedEvents afterGuard (framed a.cpu) ++ commitmentLoopEvents la a.args.commitments.size ++
      decodedEvents (test .commitments) ca ++ decodedEvents (RecordFragment.ops .begin) ea ++
      recordLoopEvents sa a.args.entries.size ++ decodedEvents (test .cells) ra =
    decodedEvents afterGuard (framed b.cpu) ++ commitmentLoopEvents lb b.args.commitments.size ++
      decodedEvents (test .commitments) cb ++ decodedEvents (RecordFragment.ops .begin) eb ++
      recordLoopEvents sb b.args.entries.size ++ decodedEvents (test .cells) rb
  rw [front, commits, exitCommit, reset, records, done]

theorem hash_preparation_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {outA outB hashedA hashedB : State}
    {setupA setupB traceA traceB : List InstructionObservation}
    (left : HashPath a outA hashedA setupA traceA) (right : HashPath b outB hashedB setupB traceB) :
    setupA = setupB := by
  rw [left.preparationTrace, right.preparationTrace, transcript_public same]
  rw [call_events_public .hash image _ _ (left.ready.pc.trans right.ready.pc.symm)
    (left.ready.stack.trans ((congrArg (· - 96#64) same.stack).trans right.ready.stack.symm))]

end Crypto.Kzg.CellChallenge.ARM64
