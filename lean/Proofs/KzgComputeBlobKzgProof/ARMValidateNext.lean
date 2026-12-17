import Proofs.KzgComputeBlobKzgProof.ARMClose
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Record}

variable {image : HashImage}

def pointCode (s : State) := Crypto.KzgValidateG1.status (commitmentBytes s)

structure AcceptedOrRejected (c : Invocation rom base s size) (v : State) : Prop where
  fit : required ≤ size
  idle : Idle c v
  same : OutputSame c v
  resume : Resume s s v
  site : v.pc = base + (if pointCode s = 0 then 88#64 else 244#64)
  status : v.readReg64 .x0 = pointCode s
  setup : v.readReg64 .x19 = (buffers s size).settings
  scalar : v.readReg64 .x25 = (buffers s size).scalar.base
  blob : v.readReg64 .x20 = (buffers s size).input.base
  commitment : v.readReg64 .x21 = (buffers s size).encoded.base
  dest : v.readReg64 .x23 = (buffers s size).output.base
  poly : v.readReg64 .x24 = (buffers s size).poly.base

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.point]

def pointLeg (base : Word) (s : State) : Trace := pointTrace base (localStack s) (pointCode s)

theorem Entered.validate (image : HashImage) (first : Entered c env u) (fpcr : BitVec 32)
    (fit : required ≤ size) :
    ∃ w, Checked image c env fpcr (32 + 8) (record (opening s) ++ record (validateLeg base s)) w ∧
      Validating c w := by
  have past := first.history image fpcr
  have pc : u.pc = base + 64#64 := by
    rw [first.site,if_pos fit]
  obtain ⟨w,turn⟩ :=
    launch_validate env (record (opening s)).length first.idle fit first.resume pc first.setup first.input first.z first.work first.output
  have next := past.step turn.run (by change 5 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.scalar,turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same first.same⟩

theorem Validating.next {load : ValidationLoad c} (p : Checked image c env fpcr k es u)
    (start : Validating c u)
    (run : ValidateRun load start.call start.args env es.length f v) :
    ∃ w, Checked image c env fpcr (k + validateBound + 8) ((es ++ f) ++ record (pointLeg base s)) w ∧
      AcceptedOrRejected c w := by
  have past := p.validate run
  obtain ⟨status,back,pc,possible,blob,key,dest,scalar,poly,setup⟩ := resume_validator start run
  obtain ⟨w,turn⟩ :=
    test_point env (es ++ f).length (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [back.stack,status] at next
  refine ⟨_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (setup.trans start.setup),
    turn.scalar.trans (scalar.trans start.scalar),turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]; rfl

#print axioms Validating.next
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
