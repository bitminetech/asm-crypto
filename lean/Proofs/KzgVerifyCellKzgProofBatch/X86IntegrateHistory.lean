import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateCycleFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.ChaCha20.X86_64 (execute)

attribute [local irreducible] advance placed added multiplied init back entered

variable {protect : Address → Prop} {first other : Cpu} {log prior : Events}

inductive History (protect : Address → Prop) (c : Context) (l : Layout) (v : Input)
    (p : Prefix) (y : Values) (es : Array CosetEvals) (u first : Cpu) :
    Nat → Cpu → Events → Prop where
  | start (entry : Cursor c l v p y es u 0 first) : History protect c l v p y es u first 0 first []
  | step {i s prior log t} (prev : History protect c l v p y es u first i s prior)
      (run : RowRun protect c l v p y es u i s log t) :
      History protect c l v p y es u first (i+1) t (prior ++ log)

attribute [local irreducible] rowCost
variable (h : History protect c l v p y es u first i s log)
include h

theorem History.cursor : Cursor c l v p y es u i s := by
  cases h with
  | start entry => exact entry
  | step _ run => exact run.next

theorem History.bound : log.length ≤ i * rowCost c := by
  induction h with
  | start => simp
  | step _ run ih =>
    rw [List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih run.bound

theorem History.keep : Arrays.Keep first s := by
  induction h with
  | start => simp [Arrays.Keep]
  | step _ run ih => exact ih.trans run.keep

theorem History.outside (q : Address) (held : protect q) (free : ¬(stack u).full.Contains q)
    (away : ¬(l.scratch v).Contains q) : (byteView s.mem).cells q = (byteView first.mem).cells q := by
  induction h with
  | start => rfl
  | step _ run ih => exact (run.outside q held free away).trans ih

theorem History.point (k : Linear) :
    Unchanged (byteView first.mem) (byteView s.mem) (Linear.output k l v) := by
  induction h with
  | start => exact fun _ _ => rfl
  | step _ run ih => exact fun q hit => (run.point k q hit).trans (ih q hit)

theorem History.column (k : Nat) (lt : k < 4) :
    Unchanged (byteView first.mem) (byteView s.mem) (Columns.area l v k) := by
  induction h with
  | start => exact fun _ _ => rfl
  | step _ run ih => exact fun q hit => (run.column k lt q hit).trans (ih q hit)

#print axioms History.cursor
#print axioms History.bound
#print axioms History.keep
#print axioms History.outside
#print axioms History.point
#print axioms History.column
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
