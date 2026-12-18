import Proofs.BlsMillerAdd.ARMPrelude

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1350000
namespace Crypto.BlsMillerAdd.ARM64

open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.BlsMiller (Layout Stage Operands Machine Schedule)
open Crypto.BlsMiller.ARM64 (Trace Path Call Evidence)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Arm64 (State)

structure Site (base : Word) (l : Layout) (own : Nat) (stage : Stage) (site : Nat)
    (s : State) (es : Trace) (out : State) : Prop where
  path : Path true base s es out
  record : ∃ head tail, Prelude base stage site s head ∧
    Evidence base l own (entered stage site s) true stage tail ∧ es = head ++ tail
  link : (entered stage site s).readReg64 .lr = base + BitVec.ofNat 64 (site + 4)
  frame : RegisterFrame keepPlatform s out

def machine (base : Word) (l : Layout) (own : Nat) : Machine State InstructionObservation :=
  ⟨l,schedule.checked,State.mem,Ready base l own,Site base l own⟩

private theorem entered_args (stage : Stage) (site : Nat) (s : State) :
    let t := entered stage site s
    let p := prepared stage s
    t.status = p.status ∧ t.sp = p.sp ∧ t.readReg64 .x0 = p.readReg64 .x0 ∧
    t.readReg64 .x1 = p.readReg64 .x1 ∧ t.readReg64 .x2 = p.readReg64 .x2 := by
  unfold entered call
  rw [call_state]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem single (base : Word) (l : Layout) (own : Nat) : (machine base l own).single := by
  intro stage off site s ok ready args
  change Ready base l own s off at ready
  change Operands l stage s.mem at args
  change schedule.checked.grant off stage site = true at ok
  obtain ⟨grant,h₁,h₂⟩ := Schedule.checked_grant ok
  obtain ⟨ports,prep,addr,target,link,mem⟩ := prepare_call base s stage off site
    ready.ctx.bounds.kind ready.ctx.bounds.space.valid grant ready.pointers ready.pc args
  obtain ⟨head,front,aligned⟩ := prefix_run ready grant addr
  have pre := ready.ctx.advance front.path (fun p _ => by rw [mem])
  have allowed : stage.op = .add → true = false := by
    simp only [schedule,Bool.and_eq_true] at grant
    exact fun h => False.elim (Stage.no_add grant.1.1.1.1.1 h)
  obtain ⟨live,sp,x,y,z⟩ := entered_args stage site s
  have entry : Call true base l own (entered stage site s) stage := by
    refine ⟨pre,ports,?_,h₁,h₂,allowed,target,live.trans (prep.live.trans ready.live),
      sp.trans prep.pointers.sp,?_,x.trans prep.left,?_,?_⟩
    · rw [mem]
      exact args
    · rw [link]
      exact aligned
    · exact y.trans prep.secondArg
    · have out := prep.output
      change (prepared stage s).readReg64 (if BlsMillerDouble.ARM64.unary stage.op then .x1 else .x2) =
        (l.slot stage.out).base at out
      split at out
      · rename_i h
        rw [if_pos h]
        exact y.trans out
      · rename_i h
        rw [if_neg h]
        exact z.trans out
  obtain ⟨tail,out,done,evidence⟩ := entry.run
  have frame := (prefix_frame stage site s).trans done.frame
  have ptr : Pointers l out :=
    ⟨(frame.regs 20#5 (by decide)).trans ready.pointers.point,
     (frame.regs 21#5 (by decide)).trans ready.pointers.affine,
     (frame.regs 22#5 (by decide)).trans ready.pointers.scalar,
     (frame.regs 19#5 (by decide)).trans ready.pointers.line,
     (frame.regs 23#5 (by decide)).trans ready.pointers.work,
     done.stack.trans entry.stack⟩
  have effect := done.effect
  rw [mem] at effect
  have step : Site base l own stage site s (head ++ tail) out :=
    ⟨front.path.append done.path,⟨head,tail,front,evidence,rfl⟩,link,frame⟩
  exact ⟨out,_,step,effect,done.advance pre,ptr,done.pc.trans link,done.live⟩

#print axioms single

end Crypto.BlsMillerAdd.ARM64
