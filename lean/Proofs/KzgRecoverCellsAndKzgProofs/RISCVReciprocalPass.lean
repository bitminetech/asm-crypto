import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalPair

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

open Crypto.HMACSHA256 (stackRegion)
variable {a : Invoke c s}

theorem Pass.back (h : Pass a xs log t) :
    t.pc = resume c ∧ Keep s t := by
  have back := h.execution.back
  rw [a.machine] at back
  exact a.ready.returned back

theorem Pass.frame (h : Pass a xs log t) (d : Divisor c l v u ys s) :
    Impact l v (stack u) .reciprocals s.mem t.mem := by
  have frame : (layoutAt a.callee.cpu).area = stackRegion (stack u).child 464 := by
    rw [a.machine]
    change stackRegion ((launch c s).reg 2) 464 = _
    rw [a.ready.fields.1,d.sp]
    simp [Stack.child,Entrance.stack]
  have result := h.execution.frame
  have ptr := (a.request_eq d)
  rw [ptr,frame,a.machine] at result
  constructor
  intro q free link miss
  exact (result q (free 464 (by change _ ≤ 2592; decide)) miss).trans (a.ready.link d.toCore q link)

theorem Pass.values (h : Pass a xs log t) (d : Divisor c l v u ys s) :
    VectorAt l v .reciprocals t.mem (Pointwise.auxiliary v ys.toArray .quotient) := by
  apply Reciprocal.answer (order := order c) (a.ready.before d)
  have out := h.execution.output
  rw [a.request_eq d,a.machine] at out
  exact out

theorem Pass.core (h : Pass a xs log t) (d : Divisor c l v u ys s) : Core l v u ys t := by
  obtain ⟨eq,live⟩ := h.back.2.main d.toCore
  exact d.toCore.update eq live (h.frame d) (by intro p; cases p)

theorem Pass.quotient (h : Pass a xs log t) (d : Divisor c l v u ys s) :
    PointLoop.Begin .quotient c l v u ys t := by
  have num := (h.frame d).vector d.data.table.room (by intro e;cases e) rfl d.numerator
  obtain ⟨_,_,_,root,_,_,_,_,dst,side,_⟩ := h.back.2
  have ptr : table s = (area l v .reciprocals).base := by rw [table,d.work,Arena.base];rfl
  refine ⟨h.core d,h.back.1,?_,⟨root.trans d.roots,dst.trans d.dest,side.trans ptr⟩⟩
  refine ⟨?_,h.values d,by intro e;cases e⟩
  rw [Pointwise.first]
  exact num

#print axioms Pass.back
#print axioms Pass.frame
#print axioms Pass.values
#print axioms Pass.core
#print axioms Pass.quotient
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
