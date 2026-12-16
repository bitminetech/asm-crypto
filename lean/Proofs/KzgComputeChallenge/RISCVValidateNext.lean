import Proofs.KzgComputeChallenge.RISCVRoute
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Record}

def pointCode (s : CPU) := Crypto.KzgValidateG1.status (commitment s)

structure AcceptedOrRejected (c : Invocation rom base s size) (v : CPU) : Prop where
  parsed : codeFor s = 0
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if pointCode s = 0 then 86#64 else 212#64)
  status : v.reg 10#5 = pointCode s
  blob : v.reg 9#5 = (buffers s size).input.base
  commitment : v.reg 18#5 = (buffers s size).commit.base
  dest : v.reg 20#5 = (buffers s size).output.base
  poly : v.reg 21#5 = (buffers s size).poly.base

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.key]

def pointLeg (base : Addr) (s : CPU) : Trace := pointTrace base

theorem Validating.next {load : ValidationLoad c} (p : Progress c env k es m u)
    (start : Validating c u)
    (run : ValidateRun (m := m) load start.call start.args env es.length f n v) :
    ∃ new w, Progress c env (k + validateBound + 8) ((es ++ f) ++ record (pointLeg base s)) new w ∧
      AcceptedOrRejected c w := by
  have past := p.validate run
  obtain ⟨status,back,pc,possible,blob,key,dest,poly⟩ := resume_validator start run
  obtain ⟨new,w,turn⟩ :=
    test_point env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.parsed,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]; rfl

#print axioms Validating.next
end Crypto.Kzg.ComputeChallenge.RISCV64
