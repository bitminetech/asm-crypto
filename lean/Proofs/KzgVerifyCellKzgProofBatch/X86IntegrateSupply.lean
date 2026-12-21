import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateReach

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

open VerifyBlobKzgProofBatch.X86_64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total


open Crypto.HMACSHA256 (regionSlice_inside)
variable {head mul mid add write tail : Events}

variable {first other : Cpu} {prior : Events}

structure Supply (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (sum coeff : Array Fr) (first : Cpu) : Prop where
  entry : Tick c l v p y es u i 0 sum coeff first
  rights : ∀ {j s prior}, Reach c l v p y es u i sum coeff first j s prior → j < 64 → Permit c s

variable (a : Supply c l v p y es u i sum coeff first)
  (b : Supply c l v p y es w i sum coeff other)
include a b

theorem Supply.paired (same : stack u = stack w) (count : Nat) (bound : count ≤ 64) :
    ∃ log m n, Reach c l v p y es u i sum coeff first count m log ∧
      Reach c l v p y es w i sum coeff other count n log := by
  induction count with
  | zero => exact ⟨[],first,other,.start a.entry,.start b.entry⟩
  | succ j ih =>
    obtain ⟨prior,s,t,h,k⟩ := ih (Nat.le_of_succ_le bound)
    have lt : j < 64 := bound
    obtain ⟨head,mul,mid,add,write,tail,left,right⟩ := (a.rights h lt).paired (b.rights k lt)
      (h.state.tick lt) (k.state.tick lt) lt same
    exact ⟨_,_,_,.step h left,.step k right⟩

theorem Supply.full (same : stack u = stack w) :
    ∃ log m n, Reach c l v p y es u i sum coeff first 64 m log ∧
      Reach c l v p y es w i sum coeff other 64 n log ∧ log.length = 64 * costPerTerm := by
  obtain ⟨log,m,n,h,k⟩ := a.paired b same 64 (Nat.le_refl _)
  exact ⟨log,m,n,h,k,h.length⟩

#print axioms Supply.paired
#print axioms Supply.full
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
