import Proofs.KzgProofImpl.ARMLaunch

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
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

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (InstructionObservation)} {x' y' : Fr}

theorem Launch.resume (h : Launch c k s u) (r : ChildReturn u t) (active : Active c t) :
    Running c t ∧ t.pc = link c.base k := by
  have g := h.start.regs
  have st := r.stack.trans (by rw [h.stack] : _ = c.frame.low)
  have regs : Registers c.entry t :=
    ⟨st,
      (r.dest.trans h.settings).trans g.settings,
      (r.source.trans h.poly).trans g.poly,
      (r.count.trans h.z).trans g.z,
      (r.index.trans h.work).trans g.work,
      (r.input.trans h.proof).trans g.proof,
      (r.output.trans h.y).trans g.y⟩
  exact ⟨⟨active,regs,r.live,h.start.mulCode⟩,r.pc.trans h.ret⟩

structure Before (c : Context) (s : State) (i : Nat) (op : Field) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 (startPC op.site)
  cursor : Cursor c.entry s i op

structure Step (c : Context) (s t : State) (i : Nat) (op : Field) (x y : Fr)
    (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  effect : Applied c.req c.frame i op (view s) (view t) x y
  running : Running c t
  pc : t.pc = link c.base op.site
  indexEq : t.readReg64 .x25 = BitVec.ofNat 64 i

theorem Step.next (h : Step c s t i .shift x y es) : Before c t i .den :=
  ⟨h.running,h.pc,⟨h.running.regs,h.indexEq,by intro impossible;cases impossible⟩⟩

theorem Launch.step (h : Launch c op.site s u) (hi : i < 4096)
    (b : Before c s i op) (r : Called c u t i op x y es) :
    Step c s t i op x y (callEvents op.site s ++ es) := by
  have path := h.path.append r.path
  have ans : Applied c.req c.frame i op (view s) (view t) x y :=
    ⟨r.effect.result,fun p hp hq => (r.effect.unchanged p hp hq).trans (h.store p hp)⟩
  have l := b.running.active.ready.layout
  obtain ⟨run,pc⟩ := h.resume r.returned (b.running.active.step path (Preserved.field l hi op ans))
  exact ⟨path,ans,run,pc,(r.returned.inverse.trans h.idx).trans b.cursor.2.1⟩

theorem Before.trace (h : Before c s i op) (g : Before d t i op) (same : Public c d) :
    callEvents op.site s = callEvents op.site t ∧
    (callEvents op.site s).length ≤ 6 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,n⟩ := call_public op.site pc sp
  exact ⟨e,Nat.le_trans n (by decide)⟩

theorem step_pair (h : Before c s i op) (g : Before d t i op) (same : Public c d)
    (hi : i < 4096) (a : Inputs c.req c.frame i op (view s) x y)
    (b : Inputs d.req d.frame i op (view t) x' y') :
    ∃ u v es, Step c s u i op x y es ∧ Step d t v i op x' y' es ∧ es.length ≤ 6 + fieldCost op := by
  have l := h.running.launch h.pc
  have r := g.running.launch g.pc
  obtain ⟨u,v,es,p,q,len⟩ := field_pair (l.field hi h.cursor) (r.field hi g.cursor) same
    (l.inputs hi a) (r.inputs hi b)
  obtain ⟨trace,bound⟩ := h.trace g same
  refine ⟨u,v,_,l.step hi h p,?_,?_⟩
  · rw [trace]
    exact r.step hi g q
  · rw [List.length_append,len]
    exact Nat.add_le_add_right bound _

end Crypto.Kzg.ProofImpl.ARM64
