import Proofs.KzgComputeKzgProof.RISCVPoint
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}

def tinyLeg (base : Addr) (s : CPU) : Trace := tinyTrace base

open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)
theorem Entered.tiny {st : TrustedSetup} (first : Entered c env m u)
    (short : size < required) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ tinyLeg base s) new w ∧
      Restoring c st w 168 := by
  have past := first.history
  have pc : u.pc = base + 166#64 := by
    rw [first.site,if_pos short]
  obtain ⟨new,w,turn⟩ :=
    mark_tiny env (opening s).length (env.board.of_system past.system) past.state first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inr rfl,?_,fun _ => turn.kept.same first.same⟩
  rw [small (setup := st) (blob := source s) (z := inputZ s) short,answer,turn.result]
  rfl

def parseLeg (base : Addr) (s : CPU) : Trace := parseTrace base

theorem Entered.parse (first : Entered c env m u)
    (fit : required ≤ size) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ parseLeg base s) new w ∧
      ParsePoint c w := by
  have past := first.history
  have pc : u.pc = base + 52#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨new,w,turn⟩ :=
    launch_parse env (opening s).length (env.board.of_system past.system) past.state first.idle fit first.resume pc first.setup first.input first.work first.output first.z first.y
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.dest,turn.poly,turn.z,turn.y,turn.kept.same first.same⟩

def statusLeg (base : Addr) (s : CPU) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked c env k es m u)
    (start : ParsePoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun start.call start.args env es.length board initial f n v) :
    ∃ new w, Checked c env (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) new w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,dest,poly,z,y,points⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.reg 10#5 = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨new,w,turn⟩ :=
    test env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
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
    exact (turn.kept.scratch p (start.call.ready.poly_inside p hit))

#print axioms ParsePoint.next

end Crypto.Kzg.ComputeKzgProof.RISCV64
