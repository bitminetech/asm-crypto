import Proofs.KzgFft.ARMLaunch

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : State} {k : Field} {i : Coords} {op : Field} {x y : Fr}
variable {es : List (InstructionObservation)} {x' y' : Fr}

theorem Launch.resume (h : Launch c k s u) (r : ChildReturn u t) (active : Active c t) :
    Running c t ∧ t.pc = link c.base k := by
  have g := h.start.regs
  have st := r.stack.trans (by rw [h.stack] : _ = c.frame.low)
  have regs : Registers c t :=
    ⟨st,(r.dest.trans h.result).trans g.vals,(r.source.trans h.point).trans g.size,
      (r.count.trans h.poly).trans g.roots,(r.index.trans h.value).trans g.flag⟩
  exact ⟨⟨active,regs,r.live⟩,r.pc.trans h.ret⟩

structure Before (c : Context) (s : State) (i : Coords) (op : Field) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 (startPC op)
  cursor : Parameters c s i op

structure Step (c : Context) (s t : State) (i : Coords) (op : Field) (x y : Fr)
    (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  effect : Applied c.req c.frame i op (view s) (view t) x y
  running : Running c t
  pc : t.pc = link c.base op
  kept : Kept s t

theorem Launch.step (h : Launch c op s u) (hi : op.Legal i c.req.n)
    (b : Before c s i op) (r : Called c u t i op x y es) :
    Step c s t i op x y (callEvents op s ++ es) := by
  have path := h.path.append r.path
  have ans : Applied c.req c.frame i op (view s) (view t) x y :=
    ⟨r.effect.result,fun p hp hq => (r.effect.unchanged p hp hq).trans (h.store p hp)⟩
  have l := b.running.active.ready.layout
  obtain ⟨run,pc⟩ := h.resume r.returned (b.running.active.step path (Preserved.field l op hi ans))
  exact ⟨path,ans,run,pc,⟨r.returned.input.trans h.roots,r.returned.output.trans h.factors,
    r.returned.inverse.trans h.inverse,r.returned.cursor.trans h.cursor,r.returned.root.trans h.root⟩⟩

theorem Before.trace (h : Before c s i op) (g : Before d t i op) (same : Public c d) :
    callEvents op s = callEvents op t ∧
    (callEvents op s).length ≤ 7 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,n⟩ := call_public op pc sp
  exact ⟨e,Nat.le_trans n (by decide)⟩

theorem step_pair (h : Before c s i op) (g : Before d t i op) (same : Public c d)
    (hi : op.Legal i c.req.n) (a : Inputs c.req c.frame i op (view s) x y)
    (b : Inputs d.req d.frame i op (view t) x' y') :
    ∃ u v es, Step c s u i op x y es ∧ Step d t v i op x' y' es ∧ es.length ≤ 7 + fieldCost op := by
  have hj : op.Legal i d.req.n := same.req ▸ hi
  have l := h.running.launch h.pc
  have r := g.running.launch g.pc
  obtain ⟨u,v,es,p,q,len⟩ := field_pair (l.field hi h.cursor) (r.field hj g.cursor) same
    (l.inputs hi a) (r.inputs hj b)
  obtain ⟨trace,bound⟩ := h.trace g same
  refine ⟨u,v,_,l.step hi h p,?_,?_⟩
  · rw [trace]
    exact r.step hj g q
  · rw [List.length_append,len]
    exact Nat.add_le_add_right bound _

#print axioms step_pair
end Crypto.Kzg.Fft.ARM64
