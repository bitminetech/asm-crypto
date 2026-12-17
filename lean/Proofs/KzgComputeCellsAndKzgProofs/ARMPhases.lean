import Proofs.KzgComputeCellsAndKzgProofs.ARMPoint
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open Crypto.Kzg.ComputeCells (fields)
open Crypto.Kzg.ComputeCells.ARM64 (parser_status)
variable {st : EthLib.Cryptography.Kzg.TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es f : Trace}

def tinyLeg (base : Word) (s : State) : Trace := tinyTrace base (localStack s)

theorem Entered.tiny (first : Entered c env u) (fpcr : BitVec 32)
    (short : size < required) :
    ∃ w, Checked c env fpcr (32 + 8) (opening s ++ tinyLeg base s) w ∧
      Restoring st c w 164 := by
  have past := first.history fpcr
  have pc : u.pc = base + 160#64 := by
    rw [first.site,if_neg (Nat.not_le.mpr short)]
  obtain ⟨w,turn⟩ :=
    mark_tiny env (opening s).length first.idle.toIntact first.resume pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [first.resume.stack] at next
  refine ⟨_,next,turn.intact,turn.resume,turn.pc,.inr rfl,?_,fun _ => turn.kept.same first.same⟩
  rw [small st _ short,answer,turn.result]
  rfl

def parseLeg (base : Word) (s : State) : Trace := parseTrace base (localStack s)

theorem Entered.parse (first : Entered c env u) (fpcr : BitVec 32)
    (fit : required ≤ size) :
    ∃ w, Checked c env fpcr (32 + 8) (opening s ++ parseLeg base s) w ∧
      ParsePoint c w := by
  have past := first.history fpcr
  have pc : u.pc = base + 68#64 := by
    rw [first.site,if_pos fit]
  obtain ⟨w,turn⟩ :=
    launch_parse env (opening s).length first.idle fit first.resume pc first.setup first.input first.work first.output first.proofs
  have next := past.step turn.run (by change 5 ≤ 8;decide)
  rw [first.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    turn.setup,turn.dest,turn.proofs,turn.poly,turn.kept.same first.same⟩

def statusLeg (base : Word) (s : State) : Trace := statusTrace base (localStack s) (codeFor s)

theorem ParsePoint.next (p : Checked c env fpcr k es u)
    (start : ParsePoint c u)
    (run : ParseRun start.call start.args env es.length f v) :
    ∃ w, Checked c env fpcr (k + parserBound + 8) ((es ++ f) ++ statusLeg base s) w ∧
      Decision c w := by
  have past := p.parse run
  obtain ⟨r,pc,possible,setup,dest,proofs,poly⟩ := resume_parser (s := s) (call := parser start.call start.args)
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
    ?_,turn.status.trans status,turn.setup.trans (setup.trans start.setup),turn.dest.trans (dest.trans start.dest),turn.proofs.trans (proofs.trans start.proofs),turn.poly.trans (poly.trans start.poly),?_⟩
  · rw [turn.pc,status]
  · intro ok
    exact ⟨u,v,start.call,start.args,start.intact,run.result,status.trans ok,turn.kept⟩

def coeffLeg (base : Word) (s : State) : Trace := coeffTrace base (localStack s)

theorem Decision.proceed (p : Checked c env fpcr k es u)
    (start : Decision c u) (ok : codeFor s = 0) :
    ∃ w, Checked c env fpcr (k + 8) (es ++ coeffLeg base s) w ∧ CoeffPoint c w := by
  have pc : u.pc = base + 92#64 := by rw [start.site,if_pos ok]
  obtain ⟨w,turn⟩ :=
    launch_coeff env es.length start.idle start.fit start.resume pc start.setup start.dest start.proofs start.poly
  have next := p.step turn.run (by change 3 ≤ 8;decide)
  rw [start.resume.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,turn.setup,turn.dest,turn.proofs,turn.poly,
    (start.accepted ok).keep turn.kept⟩

def fk20Leg (base : Word) (s : State) : Trace := fk20Trace base (localStack s)

theorem CoeffPoint.next (p : Checked c env fpcr k es u)
    (start : CoeffPoint c u) {inner : Trace}
    (run : CoeffRun start.call start.args start.canonical env es.length fpcr limit f inner v) :
    ∃ w, Checked c env fpcr (k + limit + 8) ((es ++ f) ++ fk20Leg base s) w ∧
      Fk20Point c w := by
  have past := p.coeff run
  obtain ⟨r,pc,_,setup,dest,proofs,poly⟩ := resume_coeff (base := base) (s := s)
    run.result start.args.stack start.link
  have back := start.anchor.after r
  obtain ⟨w,turn⟩ :=
    launch_fk20 env (es ++ f).length (run.idle start.intact) start.call.fit back pc
      (setup.trans start.setup) (dest.trans start.dest) (proofs.trans start.proofs) (poly.trans start.poly)
  have next := past.step turn.run (by change 6 ≤ 8;decide)
  rw [back.stack] at next
  exact ⟨_,next,turn.call,turn.args,turn.intact,turn.anchor,turn.link,
    u,v,start.source,start.call,start.args,run.result,turn.kept⟩

def successLeg (base : Word) (s : State) : Trace := successTrace base (localStack s)

theorem Fk20Point.next (p : Checked c env fpcr k es u)
    (start : Fk20Point c u) (lib : Library c st)
    (run : Gate.Run (start.gate lib) env es.length fpcr f v) :
    ∃ w, Checked c env fpcr (k + Crypto.Kzg.Fk20.ARM64.Session.instructionBound + 8) ((es ++ f) ++ successLeg base s) w ∧
      Restoring st c w 132 := by
  have past := p.fk20 run
  have r := lib.resume start.call run.result
  have pc : v.pc = base + 128#64 := run.result.pc.trans start.link
  have back := start.anchor.after r
  obtain ⟨w,turn⟩ :=
    mark_success env (es ++ f).length (lib.recover start.call run.result start.intact) back pc
  have next := past.step turn.run (by change 1 ≤ 8;decide)
  rw [back.stack] at next
  exact ⟨_,next,turn.intact,turn.resume,turn.pc,.inl rfl,
    start.value (z := v) run.result.output turn.kept turn.result⟩

#print axioms ParsePoint.next
#print axioms CoeffPoint.next
#print axioms Fk20Point.next

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
