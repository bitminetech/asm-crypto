import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleBatch

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)

variable {first other : Cpu} {log : Events}

def loopCost (n : Nat) := n * cycleCost + 3
attribute [local irreducible] cycleCost tested

inductive Loop (c : Context) (l : Layout) (v : Input)
    (p : Prefix) (y : Values) (es : Array CosetEvals) (u first : Cpu) : Events → Cpu → Prop where
  | finish {s prior tail} (reach : History c l v p y es u first v.commitments.size s prior)
      (test : Test c s) (last : Path c s tail (tested s)) (size : tail.length = 3) :
      Loop c l v p y es u first (prior ++ tail) (tested s)

theorem BatchSupply.paired (d : BatchSupply c l v p y es u first)
    (e : BatchSupply c l v p y es w other) (same : stack u = stack w)
    (left : Cursor c l v p y es u 0 first) (right : Cursor c l v p y es w 0 other) :
    ∃ log m z, Loop c l v p y es u first log m ∧ Loop c l v p y es w other log z := by
  obtain ⟨prior,s,t,h,g⟩ := d.prefix e same left right _ (Nat.le_refl _)
  obtain ⟨tail,L,R,len⟩ := h.cursor.pair g.cursor same (d.last h) (e.last g)
  exact ⟨_,_,_,.finish h (d.last h) L len,.finish g (e.last g) R len⟩

variable (h : Loop c l v p y es u first log s)
include h

theorem Loop.done : Done c l v p y es u s := by
  cases h with
  | finish reach test _ _ => exact reach.cursor.done rfl test

theorem Loop.bound : log.length ≤ loopCost v.commitments.size := by
  cases h with
  | finish reach _ _ len =>
    rw [List.length_append,len]
    exact Nat.add_le_add_right reach.bound _

theorem Loop.keep : Arrays.Keep first s := by
  cases h with
  | finish reach test _ _ => exact reach.keep.trans (reach.cursor.effect test).1

theorem Loop.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (temp : ¬(Accumulator.temporary l v).Contains q) (away : ¬(Scaling.area l v).Contains q) : (byteView s.mem).cells q = (byteView first.mem).cells q := by
  cases h with
  | finish reach test _ _ =>
    rw [(reach.cursor.effect test).2.1]
    exact reach.outside q free temp away

#print axioms BatchSupply.paired
#print axioms Loop.done
#print axioms Loop.bound
#print axioms Loop.keep
#print axioms Loop.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
