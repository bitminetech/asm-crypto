import Proofs.KzgComputeKzgProof.X86Approach
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}


theorem AtDecode.next (p : Checked c env k es u) (start : AtDecode c u)
    (run : DecodeRun start.entry env es.length f v)
    (bound : f.length ≤ decodeLimit) :
    ∃ w, Checked c env (k + decodeLimit + 8) ((es ++ f) ++ pointLeg base s) w ∧
      ScalarDecision c w := by
  have past := p.decode run bound
  have back := start.anchor.after run.resume
  have fit := start.entry.call.ready
  have status : v.regs.get .rax = pointCode s := by
    rcases run.value with ⟨zero,ok⟩ | ⟨ten,_,bad⟩
    · rw [zero,pointCode,ok.value,fieldCode]
    · rw [ten,pointCode,bad,fieldCode]
  have possible : v.regs.get .rax = 0 ∨ v.regs.get .rax = 10 :=
    run.value.imp And.left And.left
  obtain ⟨w,turn⟩ :=
    test_point env (es ++ f).length run.idle back (run.pc.trans start.link) possible
  have next := past.step turn.run (by change 2 ≤ 8;decide)
  refine ⟨_,next,start.entry.call.fit,turn.idle,turn.kept.same (run.outputs start.same),turn.resume,
    ?_,turn.status.trans status,
    turn.setup.trans ((run.run.result.saved 0).trans start.setup),
    turn.dest.trans ((run.run.result.saved 4).trans start.dest),
    turn.poly.trans ((run.run.result.saved 3).trans start.poly),
    turn.y.trans ((run.run.result.saved 5).trans start.y),
    ?_,?_⟩
  · rw [turn.pc,status]
  · apply start.parsed.keep fit
    intro p hp
    exact (Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.poly_inside p hp))).trans (run.poly p hp)
  · intro ok
    have good := run.value.resolve_right (fun bad => by
      have no : (10#64) ≠ 0 := by decide
      exact no (bad.1.symm.trans (status.trans ok)))
    apply good.2.keep fit
    exact fun p hp => Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (fit.scalar_inside p hp))

#print axioms AtDecode.next

end Crypto.Kzg.ComputeKzgProof.X86_64
