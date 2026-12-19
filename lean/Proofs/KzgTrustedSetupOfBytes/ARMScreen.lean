import Proofs.KzgTrustedSetupOfBytes.ARMInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

attribute [local irreducible] start prepared testedA testedB testedC

def screen (v : Input) (a : State) :=
  if v.lagrange.size = 196608 then
    if v.monomial.size = 196608 then testedC a else testedB a
  else testedA a

structure Fixed (u t : State) : Prop where
  lagrange : t.readReg64 .x19 = u.readReg64 .x19
  monomial : t.readReg64 .x20 = u.readReg64 .x20
  second : t.readReg64 .x21 = u.readReg64 .x21
  output : t.readReg64 .x22 = u.readReg64 .x22
  stack : t.sp = u.sp
  mem : t.mem = u.mem

  status : t.status = u.status
  platform : t.readReg64 .x18 = u.readReg64 .x18
  vectors : t.vregs = u.vregs
  fpsr : t.fpsr = u.fpsr
  threadPointer : t.tpidrEl0 = u.tpidrEl0

theorem fixedA (a : State) : Fixed (prepared a) (testedA a) := by
  unfold testedA
  generalize prepared a = u
  constructor <;> rfl

theorem fixedB (a : State) : Fixed (prepared a) (testedB a) := by
  unfold testedB testedA
  generalize prepared a = u
  constructor <;> rfl

theorem fixedC (a : State) : Fixed (prepared a) (testedC a) := by
  unfold testedC testedB testedA
  generalize prepared a = u
  constructor <;> rfl

theorem fixed (v : Input) (a : State) : Fixed (prepared a) (screen v a) := by
  unfold screen
  split
  · split
    · exact fixedC a
    · exact fixedB a
  · exact fixedA a

theorem Entry.screen_pc (p : Entry l base a) :
    (screen v a).pc = base + (if Sized v then 88#64 else 280#64) := by
  have a1 := p.first_pc p.prepared_pc
  unfold screen Sized
  by_cases ha : v.lagrange.size = 196608
  · rw [if_pos ha] at a1 ⊢
    have b1 := p.middle_pc a1
    by_cases hb : v.monomial.size = 196608
    · rw [if_pos hb] at b1 ⊢
      simpa only [ha,hb,true_and] using p.last_pc b1
    · simpa only [ha, hb,if_false,true_and,false_and] using b1
  · simpa only [ha,if_false,false_and] using a1

theorem Entry.screen_frame (p : Entry l base a) :
    Frame (stack a) (memory a) (memory (screen v a)) := by
  unfold memory
  rw [(fixed v a).mem]
  unfold prepared
  exact p.effect

theorem Entry.screen_pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp) :
    ∃ e : List InstructionObservation, e.length ≤ 22 ∧
      LinkedExecution (imageAt base) a e (screen v a) ∧ LinkedExecution (imageAt base) b e (screen v b) := by
  obtain ⟨e0,n0,x0,y0⟩ := p.begin_pair q sp
  obtain ⟨e1,n1,x1,y1⟩ := p.first_pair q sp p.prepared_pc q.prepared_pc
  have xa := x0.append x1
  have ya := y0.append y1
  unfold screen
  by_cases ha : v.lagrange.size = 196608
  · rw [if_pos ha,if_pos ha]
    have pa := p.first_pc p.prepared_pc
    have qa := q.first_pc q.prepared_pc
    rw [if_pos ha] at pa qa
    obtain ⟨e2,n2,x2,y2⟩ := p.middle_pair q sp pa qa
    have xb := xa.append x2
    have yb := ya.append y2
    by_cases hb : v.monomial.size = 196608
    · rw [if_pos hb,if_pos hb]
      have pb := p.middle_pc pa
      have qb := q.middle_pc qa
      rw [if_pos hb] at pb qb
      obtain ⟨e3,n3,x3,y3⟩ := p.last_pair q sp pb qb
      exact ⟨_,by simp only [List.length_append,n0,n1,n2,n3]; decide,xb.append x3,yb.append y3⟩
    · rw [if_neg hb,if_neg hb]
      exact ⟨_,by simp only [List.length_append,n0,n1,n2]; decide,xb,yb⟩
  · rw [if_neg ha,if_neg ha]
    exact ⟨_,by simp only [List.length_append,n0,n1]; decide,xa,ya⟩

#print axioms fixedA
#print axioms fixedB
#print axioms fixedC
#print axioms fixed
#print axioms Entry.screen_pc
#print axioms Entry.screen_frame
#print axioms Entry.screen_pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
