import Proofs.KzgVerifyKzgProof.RISCVLaunch
import Proofs.KzgVerifyKzgProof.RISCVBranch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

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
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Same (a b : CPU) : Prop where
  sp : a.reg 2#5 = b.reg 2#5
  link : a.reg 1#5 = b.reg 1#5

structure Rights (l : Layout) (v : Input) (base : Address) (a : CPU) : Prop where
  entry : Entry l v base a

theorem AtCall.paired (p : Entry l v base a) (q : Entry l v base b)
    (h : AtCall l v base a s c) (g : AtCall l v base b t c) (_same : Same a b) :
    ∃ e, List.length e = 1 ∧
      Replay base s e (entered c base s) ∧
      Replay base t e (entered c base t) := by

  have left := Wrapper.call_replay c s h.pc (p.image _ h.step.trail.toEffect) (p.code _ h.step.trail.toEffect)
  have right := Wrapper.call_replay c t g.pc (q.image _ g.step.trail.toEffect) (q.code _ g.step.trail.toEffect)
  rw [h.pc] at left
  rw [g.pc] at right
  exact ⟨_,rfl,left,right⟩

theorem Before.paired (p : Rights l v base a) (q : Rights l v base b)
    (same : Same a b) (h : Before l v base a s c) (g : Before l v base b t c) :
    ∃ e x y, List.length e ≤ 6 ∧
      Replay base s e x ∧
      Replay base t e y ∧
      Launched l v base a x c ∧ Launched l v base b y c := by
  obtain ⟨e,u,left,right⟩ := h.args_pair p.entry q.entry g same.sp
  have x := h.arrange
  have y := g.arrange
  obtain ⟨f,n,i,j⟩ := x.paired p.entry q.entry y same
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,
    x.launch,y.launch⟩

#print axioms AtCall.paired
#print axioms Before.paired

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
