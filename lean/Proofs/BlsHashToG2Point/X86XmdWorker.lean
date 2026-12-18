import Proofs.BlsHashToG2Point.X86Code
import Proofs.BlsHashToG2Point.X86XmdEnter
import Proofs.BlsXmd.X86Worker

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.X86_64

open Crypto.Baseline (Address)
open Crypto.BlsXmd.X86_64 (Context WorkerPost WorkerPublic WorkerTrace Loaded Path)

variable {l : Layout} {c : Context} {top : Address} {s t : X86.Cpu}
  {msg : Input l l.msg} {dst : Input l l.dst}

structure Expanded (g : Grant l c top) (s t : X86.Cpu) (log : List Crypto.X86_64.Event) : Prop where
  path : Path c s log t
  result : WorkerPost g.plan s t
  data : Fields l (Crypto.X86_64.byteView t.mem) 0

theorem Grant.expanded (g : Grant l c top) {log : List Crypto.X86_64.Event}
    (run : Path c s log t) (post : WorkerPost g.plan s t) :
    Expanded g s t log :=
  ⟨run,post,Fields.output (l := l) (size := g.plan.uniform.bytes) post.output⟩

theorem Grant.expand (g : Grant l c top)
    (a : msg.Grant c.sc top 592) (b : dst.Grant c.sc top 592)
    (left : XmdState g msg dst s) (right : XmdState g msg dst t)
    (x : Loaded c s) (y : Loaded c t)
    (link : BlsXmd.X86_64.link s = BlsXmd.X86_64.link t) :
    ∃ u v log, log.length ≤ g.plan.workerCost ∧ Expanded g s u log ∧ Expanded g t v log := by
  have enter := g.enter a b left
  have enter' := g.enter a b right
  obtain ⟨u,log,run,post,trace⟩ := enter.worker x
  obtain ⟨v,log',run',post',trace'⟩ := enter'.worker y
  have same : WorkerPublic (g.input msg a) (g.input dst b) s
      (g.input msg a) (g.input dst b) t :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,link,left.length.trans right.length.symm⟩
  have eq := WorkerTrace.public same trace trace'
  rw [← eq.1] at run'
  exact ⟨u,v,log,trace.bound,g.expanded run post,g.expanded run' post'⟩

#print axioms Grant.expanded
#print axioms Grant.expand

end Crypto.BlsHashToG2Point.X86_64
