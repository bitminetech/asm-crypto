import Proofs.KzgVerifyCellKzgProofBatch.RISCVScalePaired

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)

variable {first other : CPU} {log prior : Events}

inductive History (c : Context) (l : Layout) (v : Input)
    (p : Prefix) (y : Values) (es : Array CosetEvals) (u first : CPU) :
    Nat → CPU → Events → Prop where
  | start (entry : Cursor c l v p y es u 0 first) : History c l v p y es u first 0 first []
  | step {i s prior log} (prev : History c l v p y es u first i s prior)
      (run : Turn c l v p y es u i s log) :
      History c l v p y es u first (i+1) (next c s) (prior ++ log)

attribute [local irreducible] cycleCost
variable (h : History c l v p y es u first i s log)
include h

theorem History.cursor : Cursor c l v p y es u i s := by
  cases h with
  | start entry => exact entry
  | step _ run => exact run.resume

theorem History.bound : log.length ≤ i * cycleCost := by
  induction h with
  | start => simp
  | step _ run ih =>
    rw [List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih run.bound

theorem History.keep : Arrays.Keep first s := by
  induction h with
  | start => simp [Arrays.Keep]
  | step _ run ih => exact ih.trans run.keep

theorem History.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (temp : ¬(Accumulator.temporary l v).Contains q) (away : ¬(Scaling.area l v).Contains q) : s.mem.cells q = first.mem.cells q := by
  induction h with
  | start => rfl
  | step _ run ih => exact (run.outside q free temp away).trans ih

#print axioms History.cursor
#print axioms History.bound
#print axioms History.keep
#print axioms History.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
