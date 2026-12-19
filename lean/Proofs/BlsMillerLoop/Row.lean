import Reference.BlsMillerLoop
import Proofs.BlsMillerDouble.Reference
import Proofs.BlsMillerAdd.Reference

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G2 blsX millerLoop millerSteps)
open Crypto.BlsMiller (G1Xy G2Xy Step)

structure Row where
  input : Pair
  point : G2

def init (x : Pair) : Row :=
  ⟨x,⟨x.q.decode.1,x.q.decode.2,Fp2.one⟩⟩

def step (add : Bool) (r : Row) : Step :=
  let p := r.input.p.decode
  let q := r.input.q.decode
  if add then BlsMillerAdd.chord r.point q.1 q.2 p.1 p.2
  else BlsMillerDouble.tangent r.point p.1 p.2

def advance (add : Bool) (r : Row) : Row := ⟨r.input,(step add r).next⟩
def line (add : Bool) (r : Row) := (step add r).line
def bit (i : Nat) : Bool := decide ((blsX >>> i) &&& 1 = 1)
def next (i : Nat) (r : Row) :=
  let d := advance false r
  if bit i then advance true d else d

def factor (i : Nat) (r : Row) :=
  if bit i then line false r * line true (advance false r) else line false r

def finish (i : Nat) (r : Row) (f : Fp12) :=
  let p := r.input.p.decode
  let q := r.input.q.decode
  millerSteps blsX q.1 q.2 p.1 p.2 i r.point f

theorem highest : blsX.log2 = 63 := by decide +kernel

theorem initial (x : Pair) : finish 63 (init x) Fp12.one = x.value := by
  unfold Pair.value millerLoop
  rw [highest]
  rfl

theorem finish_zero (r : Row) (f : Fp12) : finish 0 r f = f := by
  simp only [finish,millerSteps]

theorem finish_succ (i : Nat) (r : Row) (f : Fp12) :
    finish (i+1) r f = finish i (next i r) (f.square * factor i r) := by
  unfold finish
  simp only [millerSteps,← BlsMillerDouble.ethlib,← BlsMillerAdd.ethlib]
  by_cases h : (blsX >>> i) &&& 1 = 1
  · simp only [h,if_true,next,bit,factor,decide_true,mul_assoc]
    rfl
  · simp only [h,if_false,next,bit,factor,decide_false,Bool.false_eq_true]
    rfl

#print axioms highest
#print axioms initial
#print axioms finish_zero
#print axioms finish_succ

end Crypto.BlsMillerLoop
