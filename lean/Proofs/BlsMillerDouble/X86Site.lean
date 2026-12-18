import Proofs.BlsMillerDouble.X86Prelude

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1800000
namespace Crypto.BlsMillerDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsMiller (Stage Layout Machine Walk Operands)
open Crypto.BlsMiller.X86_64 (Path Evidence count anchor)
variable [FeatureProfile]

structure Site (start : Cpu) (a : Authority) (l : Layout) (own : Nat) (stage : Stage) (site : Nat)
    (s : Cpu) (es : List Event) (out : Cpu) : Prop where
  path : Path false start a s es out
  record : ∃ head tail, Prelude start a l own stage site s head ∧
    Evidence (child start stage site s) a stage.op tail ∧ es = head ++ tail

def machine (start : Cpu) (a : Authority) (l : Layout) (own : Nat) : Machine Cpu Event :=
  ⟨l,checked,fun s => byteView s.mem,Ready start a l own,Site start a l own⟩

theorem single (start : Cpu) (a : Authority) (l : Layout) (own : Nat) : (machine start a l own).single := by
  intro stage off site s ok ready args
  change Ready start a l own s off at ready
  obtain ⟨head,front,reload⟩ := enter ready (stage:=stage) (site:=site) ok args
  obtain ⟨tail,out,done,evidence⟩ := front.entry.run reload ready.aligned
  have stack : out.regs.get .rsp = l.work := by rw [done.stack,front.entry.stack,BitVec.sub_add_cancel]
  have ptr : Pointers l out :=
    ⟨(done.saved 1).trans front.prep.pointers.point,
      (done.saved 2).trans front.prep.pointers.affine,
      (done.saved 2).trans front.prep.pointers.scalar,
      (done.saved 0).trans front.prep.pointers.line,
      (done.saved 3).trans front.prep.pointers.work,stack⟩
  have next : Ready start a l own out (site+5) :=
    ⟨done.advance front.entry.ctx,ready.aligned,ptr,done.pc.trans front.link,done.live⟩
  have joined : Site start a l own stage site s (head ++ tail) out :=
    ⟨front.path.append done.path,head,tail,front,evidence,rfl⟩
  exact ⟨out,_,joined,front.pushed.effect ready.ctx.bounds.space.valid front.entry.ports done.effect,next⟩

def lengthOf : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: tail => (arguments stage).length + 1 + count stage.op + lengthOf tail

variable {start other s out : Cpu} {a b : Authority} {l : Layout} {own off : Nat}
  {plan : List (Stage × Nat)} {es : List Event}

structure Sequence (start : Cpu) (a : Authority) (plan : List (Stage × Nat)) (s : Cpu)
    (es : List Event) (out : Cpu) : Prop where
  path : Path false start a s es out
  count : es.length = lengthOf plan

theorem sequence_of (w : Walk (machine start a l own) plan off s es out) :
    Sequence start a plan s es out := by
  induction w with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons stage off site tail x y z first rest _ _ step _ ih =>
    change Site start a l own stage site x first y at step
    refine ⟨step.path.append ih.path,?_⟩
    obtain ⟨_,_,p,q,rfl⟩ := step.record
    rw [List.length_append,ih.count,List.length_append,p.count,q.length,lengthOf]

theorem walk_public {t final : Cpu} {fs : List Event}
    (pc : start.rip = other.rip)
    (one : Walk (machine start a l own) plan off s es out)
    (two : Walk (machine other b l own) plan off t fs final) : es = fs := by
  induction one generalizing t fs final with
  | nil => cases two; rfl
  | @cons stage off site tail x y z first rest ready _ step _ ih =>
    cases two with
    | @cons _ _ _ _ _ v _ front last next _ nextStep more =>
      change Ready start a l own x off at ready
      change Ready other b l own t off at next
      change Site start a l own stage site x first y at step
      change Site other b l own stage site t front v at nextStep
      obtain ⟨_,_,p,q,rfl⟩ := step.record
      obtain ⟨_,_,p',q',rfl⟩ := nextStep.record
      have same := q.public q'
        (by rw [p.entry.pc,p'.entry.pc]; simp only [anchor,pc])
        (p.entry.stack.trans p'.entry.stack.symm)
        (p.entry.output.trans p'.entry.output.symm)
        (p.entry.first.trans p'.entry.first.symm)
        (p.entry.secondArg.trans p'.entry.secondArg.symm)
        (by rw [p.link,p'.link,pc])
      rw [Prelude.public ready next pc p p',same,ih more]

#print axioms single
#print axioms sequence_of
#print axioms walk_public

end Crypto.BlsMillerDouble.X86_64
