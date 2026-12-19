import Proofs.KzgTrustedSetupOfBytes.RISCVInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

attribute [local irreducible] start prepared testedA testedB testedC

def screen (v : Input) (a : CPU) :=
  if v.lagrange.size = 196608 then
    if v.monomial.size = 196608 then testedC a else testedB a
  else testedA a

structure Fixed (u t : CPU) : Prop where
  lagrange : t.reg 9 = u.reg 9
  monomial : t.reg 18 = u.reg 18
  second : t.reg 19 = u.reg 19
  output : t.reg 20 = u.reg 20
  stack : t.reg 2#5 = u.reg 2#5
  mem : t.mem = u.mem

  gp : t.reg 3 = u.reg 3
  tp : t.reg 4 = u.reg 4

theorem fixedA (a : CPU) : Fixed (prepared a) (testedA a) := by
  unfold testedA
  generalize prepared a = u
  constructor <;> simp (config := {decide := true}) [firstTest,CPU.reg,CPU.put]

theorem fixedB (a : CPU) : Fixed (prepared a) (testedB a) := by
  unfold testedB testedA
  generalize prepared a = u
  constructor <;> simp (config := {decide := true}) [firstTest,middleTest,CPU.reg,CPU.put]

theorem fixedC (a : CPU) : Fixed (prepared a) (testedC a) := by
  unfold testedC testedB testedA
  generalize prepared a = u
  constructor <;> simp (config := {decide := true}) [firstTest,middleTest,lastTest,CPU.reg,CPU.put]

theorem fixed (v : Input) (a : CPU) : Fixed (prepared a) (screen v a) := by
  unfold screen
  split
  · split
    · exact fixedC a
    · exact fixedB a
  · exact fixedA a

theorem Entry.screen_pc (p : Entry l base a) :
    (screen v a).pc = base + (if Sized v then 70#64 else 270#64) := by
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

theorem Entry.screen_pair (p : Entry l base a) (q : Entry l base b) (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e : List (List Access), e.length ≤ 27 ∧
      Replay base a e (screen v a) ∧ Replay base b e (screen v b) := by
  obtain ⟨e0,n0,x0,y0⟩ := p.begin_pair q sp
  obtain ⟨e1,n1,x1,y1⟩ := p.first_pair q p.prepared_pc q.prepared_pc
  have xa := x0.append x1
  have ya := y0.append y1
  unfold screen
  by_cases ha : v.lagrange.size = 196608
  · rw [if_pos ha,if_pos ha]
    have pa := p.first_pc p.prepared_pc
    have qa := q.first_pc q.prepared_pc
    rw [if_pos ha] at pa qa
    obtain ⟨e2,n2,x2,y2⟩ := p.middle_pair q pa qa
    have xb := xa.append x2
    have yb := ya.append y2
    by_cases hb : v.monomial.size = 196608
    · rw [if_pos hb,if_pos hb]
      have pb := p.middle_pc pa
      have qb := q.middle_pc qa
      rw [if_pos hb] at pb qb
      obtain ⟨e3,n3,x3,y3⟩ := p.last_pair q pb qb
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

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
