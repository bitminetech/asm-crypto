import Proofs.KzgVerifyBlobKzgProof.RISCVCalcLaunch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}


open Wrapper.Follow
variable {c : Calculation}
theorem AtCalc.paired (p : Entry l v base a) (q : Entry l v base b)
    (h : AtCalc l v base a s c) (g : AtCalc l v base b t c) (_same : Same a b) :
    ∃ e, List.length e = 1 ∧
      Replay base s e (entered c base s) ∧
      Replay base t e (entered c base t) := by

  have left := Wrapper.Follow.call_replay c s h.pc (p.image _ h.step.trail.toEffect) (p.code _ h.step.trail.toEffect)
  have right := Wrapper.Follow.call_replay c t g.pc (q.image _ g.step.trail.toEffect) (q.code _ g.step.trail.toEffect)
  rw [h.pc] at left
  rw [g.pc] at right
  exact ⟨_,rfl,left,right⟩


structure CalcGrants (l : Layout) (v : Input) (base : Address) (a : CPU) : Prop where
  rights : Rights l v base a
  write : (Access.write l.temp.base .double).permitted a.mem = true

theorem Calculate.args (p : CalcGrants l v base a) (h : Calculate l v base a s c) :
    Replay base s (calcLog c s) (arranged c s) := by
  have e := p.rights.entry
  apply calc_linked c s h.pc (e.image _ h.step.trail.toEffect) (e.code _ h.step.trail.toEffect)
  rw [h.temp]
  exact retained_access h.step.trail.access _ p.write

theorem Calculate.paired (p : CalcGrants l v base a) (q : CalcGrants l v base b)
    (same : Same a b) (h : Calculate l v base a s c) (g : Calculate l v base b t c) :
    ∃ e x y, List.length e ≤ 10 ∧
      Replay base s e x ∧
      Replay base t e y ∧
      CalcLaunch l v base a x c ∧ CalcLaunch l v base b y c := by
  have eq : calcLog c s = calcLog c t := by
    cases c <;> simp only [calcLog,h.pc,g.pc,h.temp,g.temp]
  have left := h.args p
  have right := g.args q
  rw [← eq] at right
  have u : (calcLog c s).length ≤ 9 := by cases c <;> exact Nat.le_of_ble_eq_true rfl
  have x := h.atCalc p.rights.entry
  have y := g.atCalc q.rights.entry
  obtain ⟨f,n,i,j⟩ := x.paired p.rights.entry q.rights.entry y same
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,
    x.launch,y.launch⟩

#print axioms AtCalc.paired
#print axioms Calculate.args
#print axioms Calculate.paired

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
