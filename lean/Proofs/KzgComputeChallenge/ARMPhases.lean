import Proofs.KzgComputeChallenge.ARMPoint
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
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Trace}

open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.ARM64 (parser_status)

def tinyLeg (base : Word) (s : State) : Trace := tinyTrace base (localStack s)

def parseLeg (base : Word) (s : State) : Trace := parseTrace base (localStack s)

theorem Entered.parse (first : Entered c env u) (fpcr : BitVec 32)
    (fit : required ≤ size) :
    ∃ w, Checked c env fpcr (32 + 8) (opening s ++ parseLeg base s) w ∧
      ParsePoint c w := by
  have past := first.history fpcr
  have pc : u.pc = base + 64#64 := by
    rw [first.site,if_pos fit]
  obtain ⟨w,turn⟩ :=
    launch_parse env (opening s).length first.idle fit first.resume pc first.input first.commitment first.work first.output
  have next := past.step turn.run (by change 5 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same first.same⟩

def statusLeg (base : Word) (s : State) : Trace := statusTrace base (localStack s) (codeFor s)

theorem ParsePoint.next (p : Checked c env fpcr k es u)
    (start : ParsePoint c u)
    (run : ParseRun start.call start.args env es.length f v) :
    ∃ w, Checked c env fpcr (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,blob,key,dest,poly⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.readReg64 .x0 = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨w,turn⟩ :=
    test env (es ++ f).length (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [back.stack,status] at next
  refine ⟨_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]

#print axioms ParsePoint.next
end Crypto.Kzg.ComputeChallenge.ARM64
