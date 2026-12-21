import Proofs.KzgRecoverCellsAndKzgProofs.ARMReciprocalInput

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Arena (VectorAt)
open CosetPhase (Divisor)
open Duplicate (Core)
open Reciprocal (spec)
open Crypto.Kzg.BatchInverse.ARM64 (request layoutAt instructionBound SameCaller Call)
attribute [local irreducible] args launch

theorem Invoke.same (a : Invoke c s) (e : Invoke c t) (d : Divisor c l v u ys s)
    (f : Divisor c l v r ys t) (top : s.sp = t.sp) :
    SameCaller a.callee e.callee := by
  refine ⟨⟨a.callee.pc.trans e.callee.pc.symm,?_,(a.request_eq d).trans (e.request_eq f).symm⟩,
    ?_,(a.input_eq d).trans (e.input_eq f).symm⟩
  · change layoutAt a.callee.cpu = layoutAt e.callee.cpu
    rw [a.machine,e.machine]
    unfold layoutAt
    rw [a.ready.fields.1,e.ready.fields.1,top]
  · rw [a.machine,e.machine]
    exact a.ready.fields.2.2.2.2.1.trans e.ready.fields.2.2.2.2.1.symm

def limit := BatchInverse.ARM64.bodyBound 8192 + 16

structure Pass {c : Context} {s : State} (a : Invoke c s) (xs log : Log) (t : State) : Prop where
  setup : Path c s xs (launch c s)
  count : xs.length ≤ 9
  execution : Reciprocals.Run a.callee log t
  cost : log.length ≤ limit

theorem Invoke.pair (a : Invoke c s) (e : Invoke c t) (d : Divisor c l v u ys s)
    (f : Divisor c l v r ys t) (top : s.sp = t.sp) :
    ∃ xs log w z, Pass a xs log w ∧ Pass e xs log z := by
  obtain ⟨xs,p,q,n⟩ := a.ready.paired e.ready top
  obtain ⟨log,w,z,h,g,lim⟩ := Reciprocals.pair a.callee e.callee (a.same e d f top)
  rw [a.request_eq d] at lim
  exact ⟨_,_,_,_,⟨p,n,h,lim⟩,⟨q,n,g,lim⟩⟩

#print axioms Invoke.same
#print axioms Invoke.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Inverting
