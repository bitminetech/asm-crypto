import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalInput

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Arena (VectorAt)
open CosetPhase (Divisor)
open Duplicate (Core)
open Reciprocal (spec)
open Crypto.Kzg.BatchInverse.RISCV64 (request layoutAt instructionBound SameCaller Call)
attribute [local irreducible] args launch

theorem Invoke.same (a : Invoke c s) (e : Invoke c t) (d : Divisor c l v u ys s)
    (f : Divisor c l v r ys t) (top : s.reg 2 = t.reg 2) :
    SameCaller a.callee e.callee := by
  refine ⟨⟨a.callee.entry.trans e.callee.entry.symm,?_,(a.request_eq d).trans (e.request_eq f).symm⟩,
    (a.input_eq d).trans (e.input_eq f).symm⟩
  · change layoutAt a.callee.cpu = layoutAt e.callee.cpu
    rw [a.machine,e.machine]
    change (⟨(launch c s).reg 2,176,288,112⟩ : BatchInverse.Stack) = ⟨(launch c t).reg 2,176,288,112⟩
    rw [a.ready.fields.1,e.ready.fields.1,top]

def limit := BatchInverse.RISCV64.bodyBound 8192 + 16

structure Pass {c : Context} {s : CPU} (a : Invoke c s) (xs log : Log) (t : CPU) : Prop where
  setup : Path c s xs (launch c s)
  count : xs.length ≤ 9
  execution : Reciprocals.Run a.callee log t
  cost : log.length ≤ limit

theorem Invoke.pair (a : Invoke c s) (e : Invoke c t) (d : Divisor c l v u ys s)
    (f : Divisor c l v r ys t) (top : s.reg 2 = t.reg 2) :
    ∃ xs log w z, Pass a xs log w ∧ Pass e xs log z := by
  obtain ⟨xs,p,q,n⟩ := a.ready.paired e.ready
  obtain ⟨log,w,z,h,g,lim⟩ := Reciprocals.pair a.callee e.callee (a.same e d f top)
  rw [a.request_eq d] at lim
  exact ⟨_,_,_,_,⟨p,n,h,lim⟩,⟨q,n,g,lim⟩⟩

#print axioms Invoke.same
#print axioms Invoke.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
