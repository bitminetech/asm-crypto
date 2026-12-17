import Proofs.KzgComputeBlobKzgProof.RISCVPoint
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es : Record} {f : Trace}

open Crypto.Kzg.ComputeCells (fields)
variable {image : HashImage}

def parseLeg (base : Addr) (s : CPU) : Trace := parseTrace base

theorem AcceptedOrRejected.parse (past : Checked image c env k es m u)
    (first : AcceptedOrRejected c u) (ok : pointCode s = 0) :
    ∃ new w, Checked image c env (k + 8) (es ++ record (parseLeg base s)) new w ∧
      ParsePoint c w := by
  have pc : u.pc = base + 74#64 := by
    rw [first.site,if_pos ok]
  obtain ⟨new,w,turn⟩ :=
    launch_parse env es.length (env.board.of_system past.system) past.state first.idle first.fit first.resume pc first.setup first.blob first.poly first.dest first.commitment first.scalar first.blob
  have next := past.step turn.run (by change 5 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.dest,turn.poly,turn.z,turn.scalar,turn.inputPtr,ok,turn.kept.same first.same⟩

def statusLeg (base : Addr) (s : CPU) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked image c env k es m u)
    (start : ParsePoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun start.call start.args env es.length board initial f n v) :
    ∃ new w, Checked image c env (k + parserBound + 8) ((es ++ record f) ++ record (statusLeg base s)) new w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,dest,poly,z,y,points⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.reg 10#5 = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨new,w,turn⟩ :=
    test env (es ++ record f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (points.trans start.setup),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly),
    turn.z.trans (z.trans start.z),turn.scalar.trans ((run.result.saved 8).trans start.scalar),turn.inputPtr.trans (y.trans start.inputPtr),start.valid,?_⟩
  · rw [turn.pc,status]
  · intro ok
    have parsed := polynomial (b := buffers s size) (c := parser start.call start.args) rfl start.args.poly
      run.result (status.trans ok)
    change Parsed (buffers s size) (inputBlob u) _ at parsed
    rw [start.intact.blob start.args] at parsed
    apply parsed.keep start.call.ready
    intro p hit
    exact (turn.kept.scratch p (start.call.ready.poly_inside p hit))

#print axioms ParsePoint.next

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
