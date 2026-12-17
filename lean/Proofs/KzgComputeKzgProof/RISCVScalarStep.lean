import Proofs.KzgComputeKzgProof.RISCVApproach
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}


theorem AtDecode.next (p : Checked c env k es m u) (start : AtDecode c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : DecodeRun start.entry env es.length board initial f n v)
    (bound : f.length ≤ decodeLimit) :
    ∃ new w, Checked c env (k + decodeLimit + 8) ((es ++ f) ++ pointLeg base s) new w ∧
      ScalarDecision c w := by
  have past := p.decode run bound
  have back := start.anchor.after run.resume
  have fit := start.entry.call.ready
  have status : v.reg 10#5 = pointCode s := by
    rcases run.value with ⟨zero,ok⟩ | ⟨ten,_,bad⟩
    · rw [zero,pointCode,ok.value,fieldCode]
    · rw [ten,pointCode,bad,fieldCode]
  obtain ⟨new,w,turn⟩ :=
    test_point env (es ++ f).length (env.board.of_system past.system) past.state run.idle back (run.pc.trans start.link)
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.entry.call.fit,turn.idle,turn.kept.same (run.outputs start.same),turn.resume,
    ?_,turn.status.trans status,
    turn.setup.trans ((run.run.result.calleeSaved 2).trans start.setup),
    turn.dest.trans ((run.run.result.calleeSaved 6).trans start.dest),
    turn.poly.trans ((run.run.result.calleeSaved 8).trans start.poly),
    turn.y.trans ((run.run.result.calleeSaved 7).trans start.y),
    turn.scalar.trans ((run.run.result.calleeSaved 9).trans start.scalar),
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

end Crypto.Kzg.ComputeKzgProof.RISCV64
