import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateOutside

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open VerifyBlobKzgProofBatch.RISCV64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total


open Crypto.HMACSHA256 (regionSlice_inside)
variable {head mul mid add write tail : Events}

variable {first other : CPU} {prior : Events}

inductive Reach (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i : Nat) (sum coeff : Array Fr) (first : CPU) :
    Nat → CPU → Events → Prop where
  | start (entry : Tick c l v p y es u i 0 sum coeff first) :
      Reach c l v p y es u i sum coeff first 0 first []
  | step {j s prior head mul mid add write tail}
      (before : Reach c l v p y es u i sum coeff first j s prior)
      (turn : Turn c l v p y es u i j sum coeff s head mul mid add write tail) :
      Reach c l v p y es u i sum coeff first (j+1) (next c s)
        (prior ++ head ++ mul ++ mid ++ add ++ write ++ tail)

variable (h : Reach c l v p y es u i sum coeff first j s prior)
include h

theorem Reach.state : Continue c l v p y es u i j sum coeff s := by
  cases h with
  | start entry => exact Continue.start entry
  | step _ turn => exact turn.resume

theorem Reach.length : prior.length = j * costPerTerm := by
  induction h with
  | start => simp
  | step _ a ih =>
    simp only [List.length_append,ih,Nat.succ_mul]
    have eq := a.size
    omega

theorem Reach.keep : Arrays.Keep first s := by
  induction h with
  | start => simp [Arrays.Keep]
  | step _ a ih => exact ih.trans a.keep

theorem Reach.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Accumulator.area l v).Contains q) (temp : ¬(Accumulator.temporary l v).Contains q) :
    s.mem.cells q = first.mem.cells q := by
  induction h with
  | start => rfl
  | step _ a ih => exact (a.outside q free away temp).trans ih

omit h in
theorem Reach.finish (z : Reach c l v p y es u i sum coeff first 64 s prior) :
    Accumulator.Progress l v y es (i+1) s.mem := z.state.data.finish

#print axioms Reach.state
#print axioms Reach.length
#print axioms Reach.keep
#print axioms Reach.outside
#print axioms Reach.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
