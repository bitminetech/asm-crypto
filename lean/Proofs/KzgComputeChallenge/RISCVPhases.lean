import Proofs.KzgComputeChallenge.RISCVPoint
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
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}

open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.RISCV64 (parser_status)

def tinyLeg (base : Addr) (s : CPU) : Trace := tinyTrace base

def parseLeg (base : Addr) (s : CPU) : Trace := parseTrace base

theorem Entered.parse (first : Entered c env m u)
    (fit : required ≤ size) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ parseLeg base s) new w ∧
      ParsePoint c w := by
  have past := first.history
  have pc : u.pc = base + 48#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨new,w,turn⟩ :=
    launch_parse env (opening s).length (env.board.of_system past.system) past.state first.idle fit first.resume pc first.input first.commitment first.work first.output
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.blob,turn.commitment,turn.dest,turn.poly,turn.kept.same first.same⟩

def statusLeg (base : Addr) (s : CPU) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked c env k es m u)
    (start : ParsePoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun start.call start.args env es.length board initial f n v) :
    ∃ new w, Checked c env (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) new w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,blob,key,dest,poly⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.reg 10#5 = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨new,w,turn⟩ :=
    test env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.blob.trans (blob.trans start.blob),
    turn.commitment.trans (key.trans start.commitment),turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly)⟩
  · rw [turn.pc,status]

#print axioms ParsePoint.next
end Crypto.Kzg.ComputeChallenge.RISCV64
