import Proofs.KzgComputeKzgProof.X86Point
import Proofs.KzgComputeKzgProof.Ownership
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

def tinyLeg (base : Val) (s : Cpu) : Trace := tinyTrace base

open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)
theorem Entered.tiny {st : TrustedSetup} (first : Entered c env u)
    (short : size < required) :
    ∃ w, Checked c env (32 + 8) (opening s ++ tinyLeg base s) w ∧
      Restoring c st w 199 := by
  have past := first.history
  have pc : u.rip = base + 194#64 := by
    rw [first.site,if_pos short]
  obtain ⟨w,turn⟩ :=
    mark_tiny env (opening s).length first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inr rfl,?_,fun _ => turn.kept.same first.same⟩
  rw [small (setup := st) (blob := source s) (z := inputZ s) short,answer,turn.result]
  rfl

def parseLeg (base : Val) (s : Cpu) : Trace := parseTrace base (s.regs.get .rsp - 56#64)

theorem Entered.parse (first : Entered c env u)
    (fit : required ≤ size) :
    ∃ w, Checked c env (32 + 8) (opening s ++ parseLeg base s) w ∧
      ParsePoint c w := by
  have past := first.history
  have pc : u.rip = base + 59#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨w,turn⟩ :=
    launch_parse env (opening s).length first.idle fit first.resume pc first.setup first.input first.work first.output first.z first.y
  have next := past.step turn.run (by change 5 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.dest,turn.poly,turn.z,turn.y,turn.kept.same first.same⟩

def statusLeg (base : Val) (s : Cpu) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked c env k es u)
    (start : ParsePoint c u)
    (run : ParseRun start.call start.args env es.length f v) :
    ∃ w, Checked c env (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,dest,poly,z,y,points⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.regs.get .rax = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨w,turn⟩ :=
    test env (es ++ f).length (run.idle start.intact) back pc possible
  have next := past.step turn.run (by change 2 ≤ 8;decide)
  refine ⟨_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (points.trans start.setup),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly),
    turn.z.trans (z.trans start.z),turn.y.trans (y.trans start.y),?_⟩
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

end Crypto.Kzg.ComputeKzgProof.X86_64
