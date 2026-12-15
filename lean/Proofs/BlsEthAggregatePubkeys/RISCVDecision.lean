import Proofs.BlsEthAggregatePubkeys.RISCVChild

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute DataGrants)
open Crypto.BlsG1Double (pointValue coordinates pointRegion)
open Crypto.BlsG1Add.Standard.RISCV64 (point_agrees)
open Crypto.BlsAggregateKeys.RISCV64 (ops_length)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000

variable {s b : Session} {t u x y : Position}

theorem local_reg (s : Session) (t : Position) (i) : (localCPU s t).reg i = t.cpu.reg i := rfl
theorem local_pc (s : Session) (t : Position) : (localCPU s t).pc = t.cpu.pc := rfl

theorem Visible.cells {c : CPU} (vis : Visible s c u) (mem : c.mem = (localCPU s t).mem)
    (p : Addr) (hit : (sc s.cpu).exclusive p) : u.cpu.mem.cells p = t.cpu.mem.cells p := by
  rw [← vis.owned _ hit,mem,local_owned s t p hit]

theorem Session.acc_valid (s : Session) : (pointRegion (layoutAt s.cpu).low).Valid := by
  change (⟨(layoutAt s.cpu).low,144⟩ : Region).Valid
  rw [← Stack.accumulator_eq]
  exact s.res.good.extent 3264 144 (by change _ ≤ 3520;decide)

theorem Session.acc_inside (s : Session) (p : Addr) (h : (pointRegion (layoutAt s.cpu).low).Contains p) :
    (layoutAt s.cpu).area.Contains p := s.res.good.acc_inside p h

theorem Visible.point {c : CPU} (vis : Visible s c u) (mem : c.mem = (localCPU s t).mem) :
    pointValue u.cpu.mem (layoutAt s.cpu).low = pointValue t.cpu.mem (layoutAt s.cpu).low :=
  point_agrees _ _ _ s.acc_valid (fun p hit => vis.cells mem p (.inl (s.acc_inside p hit)))

theorem Visible.saved {c : CPU} (vis : Visible s c u) (mem : c.mem = (localCPU s t).mem)
    (saved : Saved s t) : Saved s u :=
  fun p hit => (vis.cells mem p (.inl (s.saved_inside p hit))).trans (saved p hit)

def destination (s : CPU) := if status (list s) = 0#64 then s.pc+38#64 else s.pc+48#64

structure Selected (s : Session) (t : Position) : Prop where
  active : Running s t
  pc : t.cpu.pc = destination s.cpu
  stack : t.cpu.reg 2#5 = (layoutAt s.cpu).low
  output : t.cpu.reg 18#5 = s.cpu.reg 11#5
  code : t.cpu.reg 10#5 = status (list s.cpu)
  value : ∀ p, BlsAggregateKeys.reference (list s.cpu) = .ok p →
    pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p
  saved : Saved s t
  unchanged : Unchanged s t

theorem Aggregated.test (a : Aggregated s t) :
    ∃ u, Route s t (observations gate (localCPU s t)) u ∧ Selected s u := by
  have r := a.active.live
  have data : DataGrants gate (localCPU s t) := by rw [gate_bytes]; exact ⟨rfl,trivial⟩
  obtain ⟨u,path,v⟩ := r.retire (fragment_replay (fragments s.cpu).2.2.1
    (show (localCPU s t).pc = s.cpu.pc+36#64 from a.pc) r.loaded r.exec data)
  have h := branch (localCPU s t)
  have regs i : u.cpu.reg i = t.cpu.reg i := by rw [← v.reg,CPU.reg,h.regs];rfl
  refine ⟨u,path,a.active.next path,?_,(regs _).trans a.stack,(regs _).trans a.output,
    (regs _).trans a.code,fun p ok => (v.point h.mem).trans (a.value p ok),v.saved h.mem a.saved,
    fun p hit => (v.cells h.mem p (.inr hit)).trans (a.unchanged p hit)⟩
  rw [← v.pc,h.pc,local_pc,local_reg,a.pc,show t.cpu.reg 10 = _ from a.code,destination]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem gate_events (s t : CPU) (pc : s.pc = t.pc) :
    observations gate s = observations gate t := by
  rw [gate_bytes]
  change [[Crypto.RISCV64.Access.fetch s.pc 2]] = [[Crypto.RISCV64.Access.fetch t.pc 2]]
  rw [pc]

theorem decision (same : SamePublic s.cpu b.cpu) (l : EnvironmentEvents s) (r : EnvironmentEvents b) :
    ∃ e x y, Route s s.first e x ∧ Route b b.first e y ∧ e.length ≤ childBound s.cpu + 18 ∧
      Selected s x ∧ Selected b y := by
  obtain ⟨a,pa,h⟩ := s.enter
  obtain ⟨d,pd,g⟩ := b.enter
  obtain ⟨e,i,j,ai,dj,n,v,w⟩ := aggregate_pair h g same l r
  obtain ⟨x,ix,sel⟩ := v.test
  obtain ⟨y,jy,other⟩ := w.test
  have beginEq := launch_public (s := localCPU s s.first) (t := localCPU b b.first) same.pc same.stack
  have test := gate_events (localCPU s i) (localCPU b j) (by rw [local_pc,local_pc,v.pc,w.pc,same.pc])
  rw [← beginEq] at pd
  rw [← test] at jy
  refine ⟨_,_,_,(pa.append ai).append ix,(pd.append dj).append jy,?_,sel,other⟩
  rw [List.length_append,List.length_append,launchTrace,List.length_append,Child.events,ops_length,ops_length,ops_length]
  have length : capture.length = 16 ∧ gate.length = 1 := by decide +kernel
  rw [length.1,length.2,List.length_singleton];omega

end Crypto.BlsEthAggregatePubkeys.RISCV64
