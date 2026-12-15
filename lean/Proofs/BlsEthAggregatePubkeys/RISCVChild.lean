import Proofs.BlsEthAggregatePubkeys.RISCVAdmission

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin)
open Crypto.BlsG1Double (pointValue coordinates)
set_option maxRecDepth 20000
set_option maxHeartbeats 4600000

structure EnvironmentEvents (s : Session) where
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc s.cpu) (event tick state)

variable {s b : Session} {t u x y : Position}

def Arrived.child (h : Arrived s t) : BlsAggregateKeys.RISCV64.Session :=
  ⟨t.cpu,h.resources,restrictSchedule (shifted s.sched t.tick) h.protected,t.machine,h.active.board,h.active.state⟩

def Arrived.loop (h : Arrived s t) (env : EnvironmentEvents s) :
    BlsAggregateKeys.RISCV64.LoopResources h.child where
  image := h.addition
  event j := env.event (t.tick+j)
  permitted j cpu := by
    obtain ⟨read,write,free,perm⟩ := env.permitted (t.tick+j) cpu
    exact ⟨fun p hit => read p (.inl (h.exclusive p hit)),fun p hit => write p (h.protected p hit),
      fun p hit => free p (h.protected p hit),fun p hit => perm p (h.protected p hit)⟩

def resumeAt (t : Position) (v : BlsAggregateKeys.RISCV64.Position) : Position :=
  ⟨v.cpu,v.machine,t.tick + v.tick⟩

structure Aggregated (s : Session) (t : Position) : Prop where
  active : Running s t
  pc : t.cpu.pc = s.cpu.pc + 36#64
  stack : t.cpu.reg 2#5 = (layoutAt s.cpu).low
  output : t.cpu.reg 18#5 = s.cpu.reg 11#5
  code : t.cpu.reg 10#5 = status (list s.cpu)
  value : ∀ p, BlsAggregateKeys.reference (list s.cpu) = .ok p →
    pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p
  saved : Saved s t
  unchanged : Unchanged s t

theorem Arrived.resume (h : Arrived s t) {v : BlsAggregateKeys.RISCV64.Position} {e}
    (run : BlsAggregateKeys.RISCV64.Route h.child h.child.first e v)
    (result : BlsAggregateKeys.RISCV64.Result t.cpu v.cpu) :
    Route s t e (resumeAt t v) ∧ Aggregated s (resumeAt t v) := by
  have route : Route s t e (resumeAt t v) := by
    refine ⟨rejoin (outer := sc s.cpu) (inner := BlsAggregateKeys.RISCV64.sc t.cpu)
      (offset := t.tick) (tick := 0) (incl := h.protected)
      (fun p hit => .inl (h.exclusive p hit)) run.path,?_,run.gp,run.tp⟩
    change t.tick + v.tick = _
    rw [run.tick];simp [BlsAggregateKeys.RISCV64.Session.first]
  refine ⟨route,h.active.next route,result.pc.trans h.link,result.stack.trans h.stack,
    (result.savedRegs ⟨3,by decide⟩).trans h.output,?_,?_,?_,?_⟩
  · rw [status_eq,← h.listEq];exact result.code
  · intro p ok
    have z := result.value p (by rw [h.listEq];exact ok)
    rw [BlsAggregateKeys.RISCV64.output,h.point] at z
    exact z
  · intro p hit
    exact (route.path.run.frame p (.inr (.inl (s.saved_inside p hit)))
      (fun i hi a ha w => h.avoids p hit ((run.path.owned i hi a ha).2.1 p w))).trans (h.saved p hit)

  · intro p hit
    exact (route.path.run.frame p (.inr (.inr hit)) (fun i hi a ha w =>
      s.res.noAlias p ⟨hit,h.exclusive p ((run.path.owned i hi a ha).2.1 p w)⟩)).trans (h.unchanged p hit)

def childBound (s : CPU) := (list s).length * BlsAggregateKeys.RISCV64.roundBound + 255

theorem aggregate_pair (h : Arrived s t) (g : Arrived b u) (same : SamePublic s.cpu b.cpu)
    (l : EnvironmentEvents s) (r : EnvironmentEvents b) :
    ∃ e x y, Route s t e x ∧ Route b u e y ∧ e.length ≤ childBound s.cpu ∧ Aggregated s x ∧ Aggregated b y := by
  obtain ⟨e,x,y,left,right,n,a,c⟩ :=
    BlsAggregateKeys.RISCV64.paired_serial (s := h.child) (b := g.child) (h.public g same) (h.loop l) (g.loop r)
  obtain ⟨lt,atX⟩ := h.resume left a
  obtain ⟨rt,atY⟩ := g.resume right c
  refine ⟨e,_,_,lt,rt,?_,atX,atY⟩
  change e.length ≤ BlsAggregateKeys.RISCV64.instructionBound t.cpu at n
  rw [BlsAggregateKeys.RISCV64.instructionBound,h.listEq] at n
  exact n

end Crypto.BlsEthAggregatePubkeys.RISCV64
