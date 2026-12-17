import Proofs.KzgComputeBlobKzgProof.X86Point
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es : Record} {f : Trace}

open Crypto.Kzg.ComputeCells (fields)
variable {image : HashImage}

def parseLeg (base : Val) (s : Cpu) : Trace := parseTrace base (s.regs.get .rsp - 56#64)

theorem AcceptedOrRejected.parse (past : Checked image c env k es u)
    (first : AcceptedOrRejected c u) (ok : pointCode s = 0) :
    ∃ w, Checked image c env (k + 8) (es ++ record (parseLeg base s)) w ∧
      ParsePoint c w := by
  have pc : u.rip = base + 84#64 := by
    rw [first.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_parse env es.length first.idle first.fit first.resume pc first.setup first.blob first.poly first.dest first.commitment first.blob
  have next := past.step turn.run (by change 4 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.dest,turn.poly,turn.z,turn.inputPtr,ok,turn.kept.same first.same⟩

def statusLeg (base : Val) (s : Cpu) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked image c env k es u)
    (start : ParsePoint c u)
    (run : ParseRun start.call start.args env es.length f v) :
    ∃ w, Checked image c env (k + parserBound + 8) ((es ++ record f) ++ record (statusLeg base s)) w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,dest,poly,z,y,points⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.regs.get .rax = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨w,turn⟩ :=
    test env (es ++ record f).length (run.idle start.intact) back pc possible
  have next := past.step turn.run (by change 2 ≤ 8;decide)
  refine ⟨_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (points.trans start.setup),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly),
    turn.z.trans (z.trans start.z),turn.inputPtr.trans (y.trans start.inputPtr),start.valid,?_⟩
  · rw [turn.pc,status]
  · intro ok
    have parsed := polynomial (b := buffers s size) (c := parser start.call start.args) rfl start.args.poly
      run.result (status.trans ok)
    change Parsed (buffers s size) (inputBlob u) _ at parsed
    rw [start.intact.blob start.args] at parsed
    apply parsed.keep start.call.ready
    intro p hit
    exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (turn.kept.scratch p (start.call.ready.poly_inside p hit))

#print axioms ParsePoint.next

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
