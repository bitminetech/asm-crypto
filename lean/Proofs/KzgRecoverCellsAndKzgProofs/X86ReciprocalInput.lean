import Proofs.KzgRecoverCellsAndKzgProofs.X86ReciprocalBack
import Proofs.KzgRecoverCellsAndKzgProofs.X86ReciprocalRun
import Proofs.KzgRecoverCellsAndKzgProofs.Reciprocal

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Arena (VectorAt)
open CosetPhase (Divisor)
open Duplicate (Core)
open Reciprocal (spec)
open Crypto.Kzg.BatchInverse.X86_64 (request layoutAt instructionBound SameCaller Caller)
attribute [local irreducible] args launch

theorem Keep.main (h : Keep s t) (a : Core l v u ys s) :
    Factors.main t = Factors.main s ∧ t.ms = none := by
  obtain ⟨top,r0,_,_,r3,r4,r5,last⟩ := h
  exact ⟨by simp only [Factors.main,bank,top,r0,r3,r4,r5],last.trans a.live⟩

theorem Ready.link (r : Ready c s) (bank : Core l v u ys s)
    (q : Address) (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c s).mem).cells q = (byteView s.mem).cells q := by
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid bank.data.table.room.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,bank.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away


theorem Ready.before (r : Ready c s) (d : Divisor c l v u ys s) :
    VectorAt l v .values (byteView (launch c s).mem) (Transforms.output v ys.toArray .denominator) := by
  have f : Impact l v (stack u) .temporary (byteView s.mem) (byteView (launch c s).mem) :=
    ⟨fun q _ link _ => r.link d.toCore q link⟩
  exact f.vector d.data.table.room (by intro e; cases e) rfl d.denominator

structure Invoke (c : Context) (s : Cpu) where
  ready : Ready c s
  count : (byteView (launch c s).mem).read64 (order c) = 8192#64
  callee : Caller (target c)
  machine : callee.ctx.entry = launch c s
  feature : callee.ctx.adx = c.adx

theorem Invoke.request_eq (a : Invoke c s) (d : Divisor c l v u ys s) :
    request a.callee.ctx.entry = spec l v (order c) := by
  obtain ⟨_,v0,v1,v2,_⟩ := a.ready.fields
  have val : values s = (area l v .values).base := by
    rw [values,d.work,Arena.base];rfl
  have tab : table s = (area l v .reciprocals).base := by
    rw [table,d.work,Arena.base];rfl
  rw [a.machine,request,BatchInverse.X86_64.args,v0,v1,v2,val,tab]
  unfold BatchInverse.Request.read
  simp only [a.count]
  rfl

theorem Invoke.input_eq (a : Invoke c s) (d : Divisor c l v u ys s) :
    (request a.callee.ctx.entry).inputs (byteView a.callee.ctx.entry.mem) =
      Fft.encoded (Transforms.output v ys.toArray .denominator) := by
  rw [a.request_eq d,a.machine]
  exact Reciprocal.inputs (a.ready.before d)

#print axioms Keep.main
#print axioms Ready.link
#print axioms Ready.before
#print axioms Invoke.request_eq
#print axioms Invoke.input_eq
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
