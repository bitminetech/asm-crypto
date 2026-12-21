import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalBack
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReciprocalRun
import Proofs.KzgRecoverCellsAndKzgProofs.Reciprocal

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

theorem Keep.main (h : Keep s t) (a : Core l v u ys s) :
    Factors.main t = Factors.main s ∧ True := by
  obtain ⟨top,r0,_,_,r3,r4,r5,_,_,_,last⟩ := h
  exact ⟨by simp only [Factors.main,bank,top,r0,r3,r4,r5,last],a.live⟩

theorem Ready.link (r : Ready c s) (_d : Core l v u ys s)
    (q : Address) (_away : ¬(stack u).returnSlot.Contains q) :
    (launch c s).mem.cells q = s.mem.cells q := congrFun r.stable q


theorem Ready.before (r : Ready c s) (d : Divisor c l v u ys s) :
    VectorAt l v .values (launch c s).mem (Transforms.output v ys.toArray .denominator) := by
  have f : Impact l v (stack u) .temporary s.mem (launch c s).mem :=
    ⟨fun q _ link _ => r.link d.toCore q link⟩
  exact f.vector d.data.table.room (by intro e; cases e) rfl d.denominator

structure Access (c : Context) (s : CPU) (addr : Address) (entry : CPU) where
  ready : Ready c s
  callee : Call addr
  count : callee.cpu.mem.read64 (order c) = 8192#64
  machine : callee.cpu = entry

abbrev Invoke (c : Context) (s : CPU) := Access c s (target c) (launch c s)

theorem Access.request_eq (a : Invoke c s) (d : Divisor c l v u ys s) :
    request a.callee.cpu = spec l v (order c) := by
  obtain ⟨_,v0,v1,v2,_⟩ := a.ready.fields
  have val : values s = (area l v .values).base := by
    exact d.dest
  have tab : table s = (area l v .reciprocals).base := by
    rw [table,d.work,Arena.base];rfl
  have args : BatchInverse.RISCV64.args a.callee.cpu = (spec l v (order c)).args := by
    change (⟨a.callee.cpu.reg 10,a.callee.cpu.reg 11,a.callee.cpu.reg 12⟩ : BatchInverse.Args) = _
    rw [a.machine,v0,v1,v2,val,tab]
    rfl
  rw [request,args]
  unfold BatchInverse.Request.read
  simp only [spec,a.count]
  rfl

theorem Access.input_eq (a : Invoke c s) (d : Divisor c l v u ys s) :
    (request a.callee.cpu).inputs a.callee.cpu.mem =
      Fft.encoded (Transforms.output v ys.toArray .denominator) := by
  rw [a.request_eq d,a.machine]
  exact Reciprocal.inputs (a.ready.before d)

#print axioms Keep.main
#print axioms Ready.link
#print axioms Ready.before
#print axioms Access.request_eq
#print axioms Access.input_eq
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Inverting
