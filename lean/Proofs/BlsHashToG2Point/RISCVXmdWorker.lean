import Proofs.BlsHashToG2Point.RISCVCode
import Proofs.BlsHashToG2Point.RISCVXmdEnter
import Proofs.BlsXmd.RISCVTransport

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.Baseline (Address)
open Crypto.BlsXmd.RISCV64 (Context WorkerPost WorkerPublic WorkerTrace ReadyCode Path encoded_real)

variable {l : Layout} {c : Context} {top : Address} {s t : Crypto.RISCV64.CPU}
  {msg : Input l l.msg} {dst : Input l l.dst}

structure Expanded (g : Grant l c top) (s t : Crypto.RISCV64.CPU) (log : BlsXmd.RISCV64.Events) : Prop where
  path : Path c s log t
  result : WorkerPost g.plan (c.cpu s) (c.cpu t)
  data : Fields l t.mem 0

theorem Grant.expanded (g : Grant l c top) {log : BlsXmd.RISCV64.Events}
    (run : Path c s log t) (post : WorkerPost g.plan (c.cpu s) (c.cpu t)) :
    Expanded g s t log :=
  ⟨run,post,Fields.output (l := l) (size := g.plan.uniform.bytes) (encoded_real (c := c) (s := t) post.output)⟩

theorem Grant.expand (g : Grant l c top)
    (a : msg.Grant c.sc top 592) (b : dst.Grant c.sc top 592)
    (left : XmdState g msg dst (c.cpu s)) (right : XmdState g msg dst (c.cpu t))
    (x : ReadyCode c s) (y : ReadyCode c t)
    (link : (c.cpu s).reg 1#5 = (c.cpu t).reg 1#5) :
    ∃ u v log, log.length ≤ g.plan.workerCost ∧ Expanded g s u log ∧ Expanded g t v log := by
  have enter := g.enter a b left
  have enter' := g.enter a b right
  obtain ⟨u,log,run,post,trace⟩ := enter.worker x
  obtain ⟨v,log',run',post',trace'⟩ := enter'.worker y
  have same : WorkerPublic (g.input msg a) (g.input dst b) (c.cpu s)
      (g.input msg a) (g.input dst b) (c.cpu t) :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,link,left.length.trans right.length.symm⟩
  have eq := WorkerTrace.public same enter enter' x.worker_view y.worker_view trace trace'
  rw [← eq.1] at run'
  exact ⟨u,v,log,trace.bound,g.expanded run post,g.expanded run' post'⟩

#print axioms Grant.expanded
#print axioms Grant.expand

end Crypto.BlsHashToG2Point.RISCV64
