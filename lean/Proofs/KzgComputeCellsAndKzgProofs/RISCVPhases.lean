import Proofs.KzgComputeCellsAndKzgProofs.RISCVPoint
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.RISCV64 (parser_status)
variable {st : EthLib.Cryptography.Kzg.TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}

def tinyLeg (base : Addr) (s : CPU) : Trace := tinyTrace base

theorem Entered.tiny (first : Entered c env m u)
    (short : size < required) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ tinyLeg base s) new w ∧
      Restoring st c w 140 := by
  have past := first.history
  have pc : u.pc = base + 138#64 := by
    rw [first.site,if_pos short]
  obtain ⟨new,w,turn⟩ :=
    mark_tiny env (opening s).length (env.board.of_system past.system) past.state first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inr rfl,?_,fun _ => turn.kept.same first.same⟩
  rw [small st _ short,answer,turn.result]
  rfl

def parseLeg (base : Addr) (s : CPU) : Trace := parseTrace base

theorem Entered.parse (first : Entered c env m u)
    (fit : required ≤ size) :
    ∃ new w, Checked c env (32 + 8) (opening s ++ parseLeg base s) new w ∧
      ParsePoint c w := by
  have past := first.history
  have pc : u.pc = base + 50#64 := by
    rw [first.site,if_neg (Nat.not_lt.mpr fit)]
  obtain ⟨new,w,turn⟩ :=
    launch_parse env (opening s).length (env.board.of_system past.system) past.state first.idle fit first.resume pc first.setup first.input first.work first.output first.proofs
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.dest,turn.proofs,turn.poly,turn.kept.same first.same⟩

def statusLeg (base : Addr) (s : CPU) : Trace := statusTrace base

theorem ParsePoint.next (p : Checked c env k es m u)
    (start : ParsePoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun start.call start.args env es.length board initial f n v) :
    ∃ new w, Checked c env (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) new w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,setup,dest,proofs,poly⟩ := resume_parser (s := s) (call := parser start.call start.args)
    rfl run.result start.args.stack start.link
  have back := start.anchor.after r
  have status : v.reg 10#5 = codeFor s :=
    (parser_status (c := parser start.call start.args) rfl run.result).trans
      (congrArg (fun b => BlobToPoly.status (fields b)) (start.intact.blob start.args))
  obtain ⟨new,w,turn⟩ :=
    test env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨_,_,next,start.call.fit,turn.idle,turn.kept.same (run.unchanged start.same),turn.resume,
    ?_,turn.status.trans status,turn.setup.trans (setup.trans start.setup),turn.dest.trans (dest.trans start.dest),turn.proofs.trans (proofs.trans start.proofs),turn.poly.trans (poly.trans start.poly),?_⟩
  · rw [turn.pc,status]
  · intro ok
    exact ⟨u,v,start.call,start.args,start.intact,run.result,status.trans ok,turn.kept⟩

def coeffLeg (base : Addr) (s : CPU) : Trace := coeffTrace base

theorem Decision.proceed (p : Checked c env k es m u)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ new w, Checked c env (k + 8) (es ++ coeffLeg base s) new w ∧ CoeffPoint c w := by
  have pc : u.pc = base + 72#64 := by rw [start.site,if_pos ok]
  obtain ⟨new,w,turn⟩ :=
    launch_coeff env es.length (env.board.of_system p.system) p.state start.idle start.fit start.resume pc start.setup start.dest start.proofs start.poly
  have next := p.step turn.run (by change 4 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.setup,turn.dest,turn.proofs,turn.poly,
    (start.accepted ok).keep turn.kept⟩

def fk20Leg (base : Addr) (s : CPU) : Trace := fk20Trace base

theorem CoeffPoint.next (p : Checked c env k es m u)
    (start : CoeffPoint c u) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : CoeffRun start.call start.args start.canonical env es.length board initial limit f n v) :
    ∃ new w, Checked c env (k + limit + 8) ((es ++ f) ++ fk20Leg base s) new w ∧
      Fk20Point c w := by
  have past := p.coeff run
  obtain ⟨r,pc,_,setup,dest,proofs,poly⟩ := resume_coeff (base := base) (s := s)
    run.result start.args.stack start.link
  have back := start.anchor.after r
  obtain ⟨new,w,turn⟩ :=
    launch_fk20 env (es ++ f).length (env.board.of_system past.system) past.state (run.idle start.intact) start.call.fit back pc
      (setup.trans start.setup) (dest.trans start.dest) (proofs.trans start.proofs) (poly.trans start.poly)
  have next := past.step turn.run (by change 7 ≤ 8;decide)
  exact ⟨_,_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    u,v,start.source,start.call,start.args,run.result,turn.kept⟩

def successLeg (base : Addr) (s : CPU) : Trace := successTrace base

theorem Fk20Point.next (p : Checked c env k es m u)
    (start : Fk20Point c u) (lib : Library c st) {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : Gate.Run (start.gate lib) env es.length board initial f n v) :
    ∃ new w, Checked c env (k + Crypto.Kzg.Fk20.RISCV64.Session.instructionBound + 8) ((es ++ f) ++ successLeg base s) new w ∧
      Restoring st c w 108 := by
  have past := p.fk20 run
  have r := lib.resume start.call run.result
  have pc : v.pc = base + 106#64 := run.result.pc.trans start.link
  have back := start.anchor.after r
  obtain ⟨new,w,turn⟩ :=
    mark_success env (es ++ f).length (env.board.of_system past.system) past.state (lib.recover start.call run.result start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  exact ⟨_,_,next,turn.intact,turn.resume,turn.pc,.inl rfl,
    start.value (z := v) run.result.output turn.kept turn.result⟩

#print axioms ParsePoint.next
#print axioms CoeffPoint.next
#print axioms Fk20Point.next

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
