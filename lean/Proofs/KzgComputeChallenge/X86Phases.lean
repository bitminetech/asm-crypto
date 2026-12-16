import Proofs.KzgComputeChallenge.X86Point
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
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}

open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.X86_64 (parser_status)

def tinyLeg (base : Val) (s : Cpu) : Trace := tinyTrace base

def parseLeg (base : Val) (s : Cpu) : Trace := parseTrace base (s.regs.get .rsp - 56#64)

theorem Entered.parse (first : Entered c env u)
    (fit : required ≤ size) :
    ∃ w, Checked c env (32 + 8) (opening s ++ parseLeg base s) w ∧
      ParsePoint c w := by
  have past := first.history
  have pc : u.rip = base + 49#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨w,turn⟩ :=
    launch_parse env (opening s).length first.idle fit first.resume pc first.input first.commitment first.work first.output
  have next := past.step turn.run (by change 5 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same first.same⟩

def statusLeg (base : Val) (s : Cpu) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked c env k es u)
    (start : ParsePoint c u)
    (run : ParseRun start.call start.args env es.length f v) :
    ∃ w, Checked c env (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,blob,key,dest,poly⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.regs.get .rax = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨w,turn⟩ :=
    test env (es ++ f).length (run.idle start.intact) back pc possible
  have next := past.step turn.run (by change 2 ≤ 8;decide)
  refine ⟨_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]

#print axioms ParsePoint.next
end Crypto.Kzg.ComputeChallenge.X86_64
