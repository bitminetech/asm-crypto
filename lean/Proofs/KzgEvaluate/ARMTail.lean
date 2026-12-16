import Proofs.KzgEvaluate.ARMLoops
import Proofs.KzgEvaluate.Constants

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.ARM64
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

def FinalField (k : Field) := k = .minus ∨ k = .factor ∨ k = .finish

theorem Launch.tailField (h : Launch c op.site s u) (last : FinalField op) :
    AtField c u 0 op := by
  have r := h.start.regs
  refine ⟨h.active.ready,(by decide),h.pc,h.stack,h.ret,h.live,h.start.mulCode,
    h.left.trans ?_,h.right.trans ?_,h.dest.trans ?_⟩
  all_goals
    rcases last with rfl | rfl | rfl
    all_goals simp only [Field.site,Field.left,Field.right,Field.dest,first,second,third,
      r.stack,r.point,r.dest,r.roots,Request.dest,Request.roots,Request.scratch,
      temp,Stack.product,acc,Crypto.HMACSHA256.regionSlice,slot,
      show BitVec.ofNat 64 (32*0) = 0#64 by rfl,BitVec.add_zero] <;> first | rfl | exact BitVec.add_comm _ _

structure TailBefore (c : Context) (s : State) (op : Field) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 (startPC op.site)

structure TailStep (c : Context) (s t : State) (op : Field) (x y : Fr)
    (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  effect : Applied c.req c.frame 0 op (view s) (view t) x y
  running : Running c t
  pc : t.pc = link c.base op.site

theorem TailStep.next {after : Field} (h : TailStep c s t op x y es)
    (pc : site op.site + 4 = startPC after.site) :
    TailBefore c t after :=
  ⟨h.running,by rw [h.pc,link,pc]⟩

theorem Launch.tailStep (h : Launch c op.site s u)
    (b : TailBefore c s op) (r : Called c u t 0 op x y es) :
    TailStep c s t op x y (callEvents op.site s ++ es) := by
  have path := h.path.append r.path
  have ans : Applied c.req c.frame 0 op (view s) (view t) x y :=
    ⟨r.effect.result,fun p hp hq => (r.effect.unchanged p hp hq).trans (h.store p hp)⟩
  have l := b.running.active.ready.layout
  obtain ⟨run,pc⟩ := h.resume r.returned (b.running.active.step path (Preserved.field l (by decide) op ans))
  exact ⟨path,ans,run,pc⟩

theorem TailBefore.trace (h : TailBefore c s op) (g : TailBefore d t op) (same : Public c d) :
    callEvents op.site s = callEvents op.site t ∧
    (callEvents op.site s).length ≤ 7 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.sp = t.sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,n⟩ := call_public op.site pc sp
  exact ⟨e,Nat.le_trans n (by decide)⟩

theorem tail_pair (h : TailBefore c s op) (g : TailBefore d t op) (same : Public c d)
    (last : FinalField op) (a : Inputs c.req c.frame 0 op (view s) x y)
    (b : Inputs d.req d.frame 0 op (view t) x' y') :
    ∃ u v es, TailStep c s u op x y es ∧ TailStep d t v op x' y' es ∧ es.length ≤ 7 + fieldCost op := by
  have l := h.running.launch h.pc
  have r := g.running.launch g.pc
  obtain ⟨u,v,es,p,q,len⟩ := field_pair (l.tailField last) (r.tailField last) same
    (l.inputs (by decide) a) (r.inputs (by decide) b)
  obtain ⟨trace,bound⟩ := h.trace g same
  refine ⟨u,v,_,l.tailStep h p,?_,?_⟩
  · rw [trace]
    exact r.tailStep g q
  · rw [List.length_append,len]
    exact Nat.add_le_add_right bound _

end Crypto.Kzg.Evaluate.ARM64
