import Proofs.KzgComputeChallenge.X86Route
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Record}

def pointCode (s : Cpu) := Crypto.KzgValidateG1.status (commitment s)

structure AcceptedOrRejected (c : Invocation rom profile base s size) (v : Cpu) : Prop where
  parsed : codeFor s = 0
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.rip = base + (if pointCode s = 0 then 96#64 else 184#64)
  status : v.regs.get .rax = pointCode s
  blob : v.regs.get .rbx = (buffers s size).input.base
  commitment : v.regs.get .rbp = (buffers s size).commit.base
  dest : v.regs.get .r13 = (buffers s size).output.base
  poly : v.regs.get .r14 = (buffers s size).poly.base

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.key]

def pointLeg (base : Val) (s : Cpu) : Trace := pointTrace base

theorem Validating.next {load : ValidationLoad c} (p : Progress c env k es u)
    (start : Validating c u)
    (run : ValidateRun load start.call start.args env es.length f v) :
    ∃ w, Progress c env (k + validateBound profile + 8) ((es ++ f) ++ record (pointLeg base s)) w ∧
      AcceptedOrRejected c w := by
  have past := p.validate run
  obtain ⟨status,back,pc,possible,blob,key,dest,poly⟩ := resume_validator start run
  obtain ⟨w,turn⟩ :=
    test_point env (es ++ f).length (run.idle start.intact) back pc possible
  have next := past.step turn.run (by change 2 ≤ 8;decide)
  refine ⟨_,next,start.parsed,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]; rfl

#print axioms Validating.next
end Crypto.Kzg.ComputeChallenge.X86_64
