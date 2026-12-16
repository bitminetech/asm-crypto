import Proofs.BlsG2Mul.X86StandardInitStep

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4700000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open EthLib.Cryptography.Bls (G2)

structure Same (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  src : point s = point t
  key : scalarPtr s = scalarPtr t
  dst : output s = output t
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem Same.addr {s t : Cpu} (same : Same s t) (p : Slot) : p.addr s = p.addr t := by
  cases p <;> simp only [Slot.addr,work,same.stack,same.dst]

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c d : Invocation base} {s t u v : Cpu} {e f : Trace} {q r q' r' : G2} {k : Child}

theorem Active.stack_eq (a : Active c s) (b : Active d u) (same : Same c.cpu d.cpu) :
    s.regs.get .rsp = u.regs.get .rsp :=
  a.sp.trans ((same.addr .acc).trans b.sp.symm)

def Child.steps : Child → Nat
  | .double => doubleArgs.length+1
  | .add => addArgs.length+1
  | .finish => finalArgs.length+1

theorem Child.length (j : Child) (x : Cpu) : (j.events x).length = j.steps := by
  cases j <;> simp only [events,steps,doubleHead,addHead,finalHead,List.length_append,parent_length,
    List.length_cons,List.length_nil]

def doubleSteps := Child.double.steps + BlsG2Double.X86_64.traceBound
def addSteps (j : Child) := j.steps + BlsG2Add.X86_64.traceBound

theorem DoubleStep.length (h : DoubleStep c s t q e) : e.length = doubleSteps := by
  obtain ⟨_,_,_,run,rfl⟩ := h.route
  exact (List.length_append).trans (congrArg₂ Nat.add (Child.double.length s) (BlsG2Double.X86_64.transcript_count run))

theorem AddStep.length (h : AddStep c k s t q r e) : e.length = addSteps k := by
  obtain ⟨_,_,_,run,rfl⟩ := h.route
  exact (List.length_append).trans (congrArg₂ Nat.add (k.length s) (BlsG2Add.X86_64.route_count run))

theorem DoubleStep.events (h : DoubleStep c s t q e) (j : DoubleStep d u v q' f)
    (same : Same c.cpu d.cpu) (pc : s.rip = u.rip) (a : Active c s) (b : Active d u) : e = f := by
  obtain ⟨x,_,px,path,rfl⟩ := h.route
  obtain ⟨y,_,py,walk,rfl⟩ := j.route
  apply congrArg₂ (· ++ ·) (Child.double.events_public a.live b.live pc (a.stack_eq b same))
  have pub : BlsG2Double.X86_64.SamePublic (doubleEntry base s) (doubleEntry base u) := ⟨x.pc.trans y.pc.symm,
    x.sp.trans ((congrArg (· - 8#64) (same.addr .acc)).trans y.sp.symm),
    x.left.trans ((same.addr _).trans y.left.symm),x.target.trans ((same.addr _).trans y.target.symm),
    px.ret.trans py.ret.symm⟩
  exact BlsG2Double.X86_64.transcript_public (BlsG2Double.X86_64.clip x.resources) (BlsG2Double.X86_64.clip y.resources) pub path walk

theorem AddStep.events (h : AddStep c k s t q r e) (j : AddStep d k u v q' r' f)
    (same : Same c.cpu d.cpu) (pc : s.rip = u.rip) (a : Active c s) (b : Active d u) : e = f := by
  obtain ⟨x,_,px,path,rfl⟩ := h.route
  obtain ⟨y,_,py,walk,rfl⟩ := j.route
  apply congrArg₂ (· ++ ·) (k.events_public a.live b.live pc (a.stack_eq b same))
  have pub : BlsG2Add.X86_64.SamePublic (k.entered base s) (k.entered base u) := ⟨x.pc.trans y.pc.symm,
    x.sp.trans ((congrArg (· - 8#64) (same.addr .acc)).trans y.sp.symm),
    x.left.trans ((same.addr _).trans y.left.symm),x.right.trans ((same.addr _).trans y.right.symm),
    x.target.trans ((same.addr _).trans y.target.symm),px.ret.trans py.ret.symm⟩
  exact BlsG2Add.X86_64.call_public (BlsG2Add.X86_64.clip x.resources) (BlsG2Add.X86_64.clip y.resources) pub path walk

#print axioms DoubleStep.events
#print axioms AddStep.events
end Crypto.BlsG2Mul.Standard.X86_64
