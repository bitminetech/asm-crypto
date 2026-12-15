import Proofs.BlsAggregateKeys.RISCVAddResources

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun Path restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin)
open Crypto.BlsG1AddAffine.RISCV64 (SamePublic traceBound)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Call SailExecution Result paired_scheduled)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 23000
set_option maxHeartbeats 6200000

structure LoopResources (s : Session) where
  image : AdditionImage s.cpu
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (sc s.cpu) (event tick state)

variable {s b : Session} {t x : Position} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Adding.same (l : Adding s i k p q t) (r : Adding b i k p q x)
    (same : Public s.cpu b.cpu) : SamePublic t.cpu x.cpu := by
  have lo : (layoutAt s.cpu).low = (layoutAt b.cpu).low := congrArg (· - 496#64) same.stack
  have sp := l.active.stack.trans ((congrArg (· - 496#64) same.stack).trans r.active.stack.symm)
  exact ⟨l.pc.trans ((congrArg addBase same.pc).trans r.pc.symm),sp,
    l.areas.first.trans (lo.trans r.areas.first.symm),
    (exact_point l.operands.first).trans (exact_point r.operands.first).symm,
    l.operands.second.trans r.operands.second.symm,
    l.areas.second.trans ((congrArg (· + 144#64) lo).trans r.areas.second.symm),
    l.areas.destination.trans ((congrArg (· + 240#64) lo).trans r.areas.destination.symm),
    l.link.trans ((congrArg (· + 154#64) same.pc).trans r.link.symm)⟩

variable {m : Machine} {tick : Nat} {c : Call (addBase s.cpu.pc)}

def addEnvironment (r : LoopResources s) (h : Adding s i k p q ⟨c.cpu,m,tick⟩) : c.Environment where
  schedule := restrictSchedule (shifted s.sched tick) h.protected
  event j := r.event (tick+j)
  permitted j cpu := by
    obtain ⟨read,write,free,perm⟩ := r.permitted (tick+j) cpu
    exact ⟨fun x hit => read x (h.exclusive x hit),fun x hit => write x (h.protected x hit),
      fun x hit => free x (h.protected x hit),fun x hit => perm x (h.protected x hit)⟩
  machine := m
  board := h.active.running.board
  initial := h.active.running.state
  placement := h.place r.image

theorem finish_add (r : LoopResources s) (h : Adding s i k p q ⟨c.cpu,m,tick⟩)
    {e : Events} {u : CPU} (run : SailExecution c (addEnvironment r h) e u)
    (z : Result c u) (rights : ∀ j ∈ e, ∀ a ∈ j,
      CallAccess (BlsG1AddAffine.RISCV64.scopeAt c.cpu) (memoryEvent a)) :
    ∃ y, Route s ⟨c.cpu,m,tick⟩ e y ∧ Added s i (G1.add p q) y := by
  obtain ⟨n,ops,v,sys⟩ := run
  have path : Path (addScope ⟨c.cpu,m,tick⟩) (restrictSchedule (shifted s.sched tick) h.protected)
      0 m c.cpu e n u :=
    ⟨by simpa only [List.append_nil] using (NativeRun.segment .aes ops (.nil ..)),v,sys,rights⟩
  have route : Route s ⟨c.cpu,m,tick⟩ e ⟨u,n,tick+e.length⟩ :=
    ⟨rejoin (outer := sc s.cpu) h.exclusive path,rfl,z.platform.1,z.platform.2⟩
  have areas := h.areas_at
  have active := h.active.child route z.caller.sp rights (fun x away hit =>
    hit.elim (fun out => away.2.2 (areas.dest_inside x out)) (fun stack => away.2.1 (areas.subset x stack)))
  have value := z.value.trans h.operands.sum
  have dest : (BlsG1AddAffine.RISCV64.layout c.cpu).destination = (layoutAt s.cpu).low+240#64 :=
    areas.destination
  rw [dest] at value
  exact ⟨_,route,active,z.caller.pc.trans h.link,
    ⟨(z.caller.saved 3).trans h.regs.output,(z.caller.saved 4).trans h.regs.key,
      (z.caller.saved 5).trans h.regs.count⟩,value⟩

theorem add_pair (same : Public s.cpu b.cpu) (l : Adding s i k p q t) (r : Adding b i k p q x)
    (ls : LoopResources s) (lb : LoopResources b) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧ e.length ≤ traceBound ∧
      Added s i (G1.add p q) u ∧ Added b i (G1.add p q) y := by
  obtain ⟨c,ca⟩ := l.admit ls.image
  obtain ⟨d,db⟩ := r.admit lb.image
  rcases t with ⟨a,m,j⟩
  rcases x with ⟨b',n,f⟩
  change c.cpu = a at ca
  change d.cpu = b' at db
  subst a b'
  obtain ⟨u,y,e,ra,rb,fa,fb,bound,wa,wb⟩ := paired_scheduled c d (addEnvironment ls l)
    (addEnvironment lb r) (l.same r same)
  obtain ⟨v,av,z⟩ := finish_add ls l ra fa wa
  obtain ⟨w,aw,g⟩ := finish_add lb r rb fb wb
  exact ⟨e,v,w,av,aw,bound,z,g⟩

#print axioms add_pair
end Crypto.BlsAggregateKeys.RISCV64
