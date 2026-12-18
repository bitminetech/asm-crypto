import Proofs.BlsMiller.X86Push
import Proofs.BlsMillerAdd.X86Certified

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX wrapperEvents)
open Crypto.BlsMiller (Layout Stage Operands Ports)
open Crypto.BlsMiller.X86_64 (Path Context Call branchEvent anchor arithmeticPool certified_at
  wrapper_replay reloads)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]

omit [FeatureProfile] in
private theorem grants (a : Authority) (s : Cpu) (stage : Stage) :
    DataGrants a (arguments stage) s := by
  obtain ⟨op,lhs,rhs,dest⟩ := stage
  cases op
  all_goals first
    | exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    | exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

omit [FeatureProfile] in
private theorem args_public (stage : Stage) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (arguments stage) s = wrapperEvents (arguments stage) t := by
  obtain ⟨op,lhs,rhs,dest⟩ := stage
  cases op <;> simp (config := {decide := true}) [wrapperEvents,arguments,address,ptr,
    Crypto.BlsFp2Neg.X86_64.lea_reg,ls,lt,pc,Crypto.P256.ModAdd.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses]

structure Ready (start : Cpu) (a : Authority) (l : Layout) (own : Nat) (s : Cpu) (off : Nat) : Prop where
  ctx : Context true start a l own s
  aligned : (arithmeticPool true start .multiply).base.toNat % 8 = 0
  pointers : Pointers l s
  pc : s.rip = start.rip + BitVec.ofNat 64 off
  live : s.ms = none

def child (start : Cpu) (stage : Stage) (site : Nat) (s : Cpu) :=
  entered hasADX start.rip stage site (prepared stage s)

structure Prelude (start : Cpu) (a : Authority) (l : Layout) (own : Nat)
    (stage : Stage) (site : Nat) (s : Cpu) (head : List Event) : Prop where
  path : Path true start a s head (child start stage site s)
  entry : Call true start a l own (child start stage site s) stage
  link : (child start stage site s).mem.readSize .q ((child start stage site s).regs.get .rsp) =
    resume start.rip site
  pushed : BlsMiller.X86_64.Pushed l s (child start stage site s)
  prep : Prepared l stage s (prepared stage s)
  count : head.length = (arguments stage).length + 1
  trace : head = wrapperEvents (arguments stage) s ++
    [branchEvent (prepared stage s) (call hasADX stage site)]

variable {start other s t : Cpu} {a b : Authority} {l : Layout} {own off site : Nat}
  {stage : Stage} {es fs : List Event}

theorem enter (ready : Ready start a l own s off) (ok : checked.grant off stage site = true)
    (args : Operands l stage (byteView s.mem)) :
    ∃ es, Prelude start a l own stage site s es ∧ reloads stage := by
  obtain ⟨grant,h₁,h₂,fragment,bound,strict,reload⟩ := certified_at ok
  have raw := grant
  simp only [schedule,Bool.and_eq_true,decide_eq_true_eq] at raw
  have allowed : stage.op = .add → true = false := fun h => False.elim (Stage.no_add raw.1.1.1.1 h)
  have target := ready.ctx.target stage.op allowed
  have valid := ready.ctx.bounds.space.valid
  obtain ⟨ports,prep,addr,stepCall,pc,sp,mem⟩ := prepare_call hasADX start.rip s stage off site
    ready.ctx.bounds.kind valid grant ready.pointers ready.pc ready.live target args
  have rights := ready.ctx.codeRights (.piece .main ())
  obtain ⟨head,replay,len,trace⟩ := wrapper_replay fragment ready.pc
    (ready.ctx.code (.piece .main ())) rights (grants a s stage) prep.live
  have path := ready.ctx.branch replay addr prep.pointers.sp prep.live
    (Nat.le_of_lt strict) bound (disp := BitVec.ofInt 64 (delta hasADX stage.op - site - 5)) raw.2 stepCall
  have link : (child start stage site s).mem.readSize .q ((child start stage site s).regs.get .rsp) =
      resume start.rip site := by
    unfold child
    rw [sp,mem,Crypto.X86_64.read64_write64]
  obtain ⟨pushed,ctx⟩ := ready.ctx.pushed (child:=child start stage site s) mem
  have dest : (child start stage site s).regs.get
      (if BlsMillerDouble.X86_64.unary stage.op then .rsi else .rdx) = (l.slot stage.out).base := by
    have result := prep.output
    change (prepared stage s).regs.get
      (if BlsMillerDouble.X86_64.unary stage.op then .rsi else .rdx) = _ at result
    split at result
    · rename_i h; rw [if_pos h]; exact result
    · rename_i h; rw [if_neg h]; exact result
  have entry : Call true start a l own (child start stage site s) stage :=
    ⟨ctx,ports,pushed.inputs valid args,h₁,h₂,allowed,pc,prep.live,sp,
      by rw [link]; exact (rights.code (site+5) strict).1,
      prep.left,prep.secondArg,dest⟩
  refine ⟨head ++ [branchEvent (prepared stage s) (call hasADX stage site)],
    ⟨path,entry,link,pushed,prep,?_,?_⟩,reload⟩
  · rw [List.length_append,len]; rfl
  · rw [trace]

theorem Prelude.public (r : Ready start a l own s off) (q : Ready other b l own t off)
    (pc : start.rip = other.rip)
    (u : Prelude start a l own stage site s es) (v : Prelude other b l own stage site t fs) :
    es = fs := by
  have pos : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  rw [u.trace,v.trace,args_public stage pos r.live q.live]
  simp only [branchEvent,u.prep.pc,v.prep.pc,pos,u.prep.pointers.sp,v.prep.pointers.sp]

#print axioms enter
#print axioms Prelude.public

end Crypto.BlsMillerAdd.X86_64
