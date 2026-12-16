import Proofs.KzgComputeChallenge.ARMRoute
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Record}

def pointCode (s : State) := Crypto.KzgValidateG1.status (commitment s)

structure AcceptedOrRejected (c : Invocation rom base s size) (v : State) : Prop where
  parsed : codeFor s = 0
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if pointCode s = 0 then 108#64 else 216#64)
  status : v.readReg64 .x0 = pointCode s
  blob : v.readReg64 .x19 = (buffers s size).input.base
  commitment : v.readReg64 .x20 = (buffers s size).commit.base
  dest : v.readReg64 .x22 = (buffers s size).output.base
  point : v.readReg64 .x24 = (buffers s size).point.base

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.key]

def pointLeg (base : Word) (s : State) : Trace := pointTrace base (localStack s) (pointCode s)

theorem Validating.next {load : ValidationLoad c} (p : Progress c env fpcr k es u)
    (start : Validating c u)
    (run : ValidateRun load start.call start.args env es.length f v) :
    ∃ w, Progress c env fpcr (k + validateBound + 8) ((es ++ f) ++ record (pointLeg base s)) w ∧
      AcceptedOrRejected c w := by
  have past := p.validate run
  obtain ⟨status,back,pc,possible,blob,key,dest,poly⟩ := resume_validator start run
  obtain ⟨w,turn⟩ :=
    test_point env (es ++ f).length (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [back.stack,status] at next
  refine ⟨_,next,start.parsed,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.point.trans (poly.trans start.point)⟩
  · rw [turn.pc,status]; rfl

#print axioms Validating.next
end Crypto.Kzg.ComputeChallenge.ARM64
