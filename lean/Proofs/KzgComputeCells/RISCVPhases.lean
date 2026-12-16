import Proofs.KzgComputeCells.RISCVPoint
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation base s size} {env : Environment base s size} {m n : Machine} {es f : Trace}

def tinyLeg (base : Addr) (s : CPU) : Trace := tinyTrace base

theorem Entered.tiny (first : Entered c env m u)
    (short : size < required) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ tinyLeg base s) new w ∧
      Restoring c w 134 := by
  have past := first.history
  have pc : u.pc = base + 132#64 := by
    rw [first.site,if_pos short]
  obtain ⟨new,w,turn⟩ :=
    mark_tiny env (opening s).length (env.board.of_system past.system) past.state first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inr rfl,?_,fun _ => turn.kept.same first.same⟩
  rw [small _ short,answer,turn.result]
  rfl

def parseLeg (base : Addr) (s : CPU) : Trace := parseTrace base

theorem Entered.parse (first : Entered c env m u)
    (fit : required ≤ size) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ parseLeg base s) new w ∧
      ParsePoint c w := by
  have past := first.history
  have pc : u.pc = base + 46#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨new,w,turn⟩ :=
    launch_parse env (opening s).length (env.board.of_system past.system) past.state first.idle fit first.resume pc first.input first.work first.output
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.dest,turn.poly,turn.kept.same first.same⟩

def statusLeg (base : Addr) (s : CPU) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked c env k es m u)
    (start : ParsePoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun start.call start.args env es.length board initial f n v) :
    ∃ new w, Checked c env (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) new w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,dest,poly⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.reg 10#5 = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨new,w,turn⟩ :=
    test env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.dest.trans (dest.trans start.dest),turn.poly.trans (poly.trans start.poly),?_⟩
  · rw [turn.pc,status]
  · intro ok
    exact ⟨u,v,start.call,start.args,start.intact,run.result,status.trans ok,turn.kept⟩

def coeffLeg (base : Addr) (s : CPU) : Trace := coeffTrace base

theorem Decision.proceed (p : Checked c env k es m u)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ new w, Checked c env (k + 8) (es ++ coeffLeg base s) new w ∧ CoeffPoint c w := by
  have pc : u.pc = base + 68#64 := by rw [start.site,if_pos ok]
  obtain ⟨new,w,turn⟩ :=
    launch_coeff env es.length (env.board.of_system p.system) p.state start.idle start.fit start.resume pc start.dest start.poly
  have next := p.step turn.run (by change 5 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.dest,turn.poly,turn.roots,
    (start.accepted ok).keep turn.kept⟩

def extendLeg (base : Addr) (s : CPU) : Trace := extendTrace base

theorem CoeffPoint.next (p : Checked c env k es m u)
    (start : CoeffPoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : CoeffRun start.call start.args start.canonical env es.length board initial limit f n v) :
    ∃ new w, Checked c env (k + limit + 8) ((es ++ f) ++ extendLeg base s) new w ∧
      ExtendPoint c w := by
  have past := p.coeff run
  obtain ⟨r,pc,_,dest,poly,roots⟩ := resume_coeff (base := base) (s := s)
    run.result start.args.stack start.link
  have back := start.anchor.after r
  obtain ⟨new,w,turn⟩ :=
    launch_extend env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) start.call.fit back pc
      (dest.trans start.dest) (poly.trans start.poly) (roots.trans start.roots)
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    u,v,start.source,start.call,start.args,run.result,turn.kept⟩

def successLeg (base : Addr) (s : CPU) : Trace := successTrace base

theorem ExtendPoint.next (p : Checked c env k es m u)
    (start : ExtendPoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ExtendRun start.call start.args start.canonical env es.length board initial limit f n v) :
    ∃ new w, Checked c env (k + limit + 8) ((es ++ f) ++ successLeg base s) new w ∧
      Restoring c w 102 := by
  have past := p.extend run
  obtain ⟨r,pc,zero⟩ := resume_extend (base := base) (s := s)
    run.result start.args.stack start.link
  have back := start.anchor.after r
  obtain ⟨new,w,turn⟩ :=
    mark_success env (es ++ f).length (env.board.of_system past.system) past.state (run.intact start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  exact ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inl rfl,
    (start.value run.result).after turn.kept (turn.result.trans zero.symm)⟩

#print axioms ParsePoint.next
#print axioms CoeffPoint.next
#print axioms ExtendPoint.next

end Crypto.Kzg.ComputeCells.RISCV64
