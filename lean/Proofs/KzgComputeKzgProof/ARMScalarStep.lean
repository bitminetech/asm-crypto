import Proofs.KzgComputeKzgProof.ARMApproach
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}


theorem AtDecode.next (p : Checked c env fpcr k es u) (start : AtDecode c u)
    (run : DecodeRun start.entry env es.length f v)
    (bound : f.length ≤ decodeLimit) :
    ∃ w, Checked c env fpcr (k + decodeLimit + 8) ((es ++ f) ++ pointLeg base s) w ∧
      ScalarDecision c w := by
  have past := p.decode run bound
  have back := start.anchor.after run.resume
  have fit := start.entry.call.ready
  have status : v.readReg64 .x0 = pointCode s := by
    rcases run.value with ⟨zero,ok⟩ | ⟨ten,_,bad⟩
    · rw [zero,pointCode,ok.value,fieldCode]
    · rw [ten,pointCode,bad,fieldCode]
  obtain ⟨w,turn⟩ :=
    test_point env (es ++ f).length run.idle back (run.pc.trans start.link)
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [back.stack,status] at next
  refine ⟨_,next,start.entry.call.fit,turn.idle,turn.kept.same (run.outputs start.same),turn.resume,
    ?_,turn.status.trans status,
    turn.setup.trans ((congrFun run.run.result.abi.nonvolatile 1).trans start.setup),
    turn.dest.trans ((congrFun run.run.result.abi.nonvolatile 5).trans start.dest),
    turn.poly.trans ((congrFun run.run.result.abi.nonvolatile 7).trans start.poly),
    turn.y.trans ((congrFun run.run.result.abi.nonvolatile 6).trans start.y),
    turn.scalar.trans ((congrFun run.run.result.abi.nonvolatile 8).trans start.scalar),
    ?_,?_⟩
  · rw [turn.pc,status]
  · apply start.parsed.keep fit
    intro p hp
    exact (turn.kept.scratch p (fit.poly_inside p hp)).trans (run.poly p hp)
  · intro ok
    have good := run.value.resolve_right (fun bad => by
      have no : (10#64) ≠ 0 := by decide
      exact no (bad.1.symm.trans (status.trans ok)))
    apply good.2.keep fit
    exact fun p hp => (turn.kept.scratch p (fit.scalar_inside p hp))

#print axioms AtDecode.next

end Crypto.Kzg.ComputeKzgProof.ARM64
