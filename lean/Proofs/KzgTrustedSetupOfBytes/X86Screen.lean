import Proofs.KzgTrustedSetupOfBytes.X86Inspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start prepared testedA testedB testedC

def screen (v : Input) (a : Cpu) :=
  if v.lagrange.size = 196608 then
    if v.monomial.size = 196608 then testedC a else testedB a
  else testedA a

structure Fixed (u t : Cpu) : Prop where
  lagrange : t.regs.get .rbx = u.regs.get .rbx
  monomial : t.regs.get .rbp = u.regs.get .rbp
  second : t.regs.get .r12 = u.regs.get .r12
  output : t.regs.get .r13 = u.regs.get .r13
  stack : t.regs.get .rsp = u.regs.get .rsp
  mem : t.mem = u.mem

  live : t.ms = u.ms

theorem fixedA (a : Cpu) : Fixed (prepared a) (testedA a) := by
  unfold testedA
  generalize prepared a = u
  constructor <;> rfl

theorem fixedB (a : Cpu) : Fixed (prepared a) (testedB a) := by
  unfold testedB testedA
  generalize prepared a = u
  constructor <;> rfl

theorem fixedC (a : Cpu) : Fixed (prepared a) (testedC a) := by
  unfold testedC testedB testedA
  generalize prepared a = u
  constructor <;> rfl

theorem fixed (v : Input) (a : Cpu) : Fixed (prepared a) (screen v a) := by
  unfold screen
  split
  · split
    · exact fixedC a
    · exact fixedB a
  · exact fixedA a

theorem Entry.screen_pc (p : Entry l base fast auth a) :
    (screen v a).rip = base + (if Sized v then 69#64 else 281#64) := by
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

theorem Entry.screen_frame (p : Entry l base fast auth a) :
    Frame (stack a) (memory a) (memory (screen v a)) := by
  unfold memory
  rw [(fixed v a).mem]
  unfold prepared
  exact p.effect

theorem Entry.screen_pair (p : Entry l base fast auth a) (q : Entry l base fast right b) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e : List Event, e.length ≤ 17 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a e (screen v a) ∧ LinkedReplay (profileWrapperFamily fast base) right b e (screen v b) := by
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

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
