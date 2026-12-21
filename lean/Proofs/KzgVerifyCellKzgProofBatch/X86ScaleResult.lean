import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleReturn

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

open Crypto.Kzg.FrPow.X86_64 (totalStack outputArea inputArea answer originalFr)
open Crypto.HMACSHA256 (stackRegion)
open BatchInverse (residue)
open FrInverse (encodeValue decode_encodeValue)
open EthLib.Cryptography.Bls (Fr)
attribute [local irreducible] entered powered
variable {r : Request c s} {log : Events}
variable (h : Visit c l v p y es u i s)
include h

theorem Visit.regions :
    (inputArea (entered c s)).base = (Shifts.cell l v i).base ∧
    outputArea (entered c s) = Accumulator.temporary l v ∧
    totalStack (entered c s) = stackRegion (stack u).child 200 := by
  obtain ⟨src,_,out,sp,_⟩ := h.fields
  refine ⟨src,?_,?_⟩
  · rw [outputArea,out];rfl
  · rw [totalStack,sp];simp [Stack.child,Entrance.stack]

theorem Visit.result (child : PowerRun r log) :
    residue (byteView (powered c s).mem) (Accumulator.temporary l v).base =
      encodeValue ((y.shifts[i]'(h.lt.trans_eq h.cursor.progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64)) := by
  have value := child.result.value
  rw [r.cpu] at value
  unfold answer originalFr at value
  rw [raw,raw,h.regions.1,h.regions.2.1,h.exp,h.inputs.source.shift i
    (h.lt.trans_eq h.inputs.source.batch.shifts.symm),decode_encodeValue] at value
  rw [← Scaling.pow64]
  exact value

theorem Visit.frame (child : PowerRun r log) (q : Address)
    (free : ¬(stackRegion (stack u).child 200).Contains q)
    (away : ¬(Accumulator.temporary l v).Contains q) :
    (byteView (powered c s).mem).cells q = (byteView (entered c s).mem).cells q := by
  have kept := child.result.frame q
  rw [r.cpu,h.regions.2.1,h.regions.2.2] at kept
  exact kept free away

theorem Visit.outside (child : PowerRun r log) (q : Address)
    (free : ¬(stack u).full.Contains q) (away : ¬(Accumulator.temporary l v).Contains q) :
    (byteView (powered c s).mem).cells q = (byteView s.mem).cells q := by
  have small : 200 ≤ (stack u).depth := by change _ ≤ 3688;decide
  exact (h.frame child q (fun bad => free (Stack.child_in h.cursor.bank.room.space.room small q bad))
    away).trans (h.inputFrame q free)

theorem Visit.progress (child : PowerRun r log) :
    Scaling.Progress l v y es i (byteView (powered c s).mem) := by
  have room := h.cursor.bank.room
  exact h.cursor.progress.move room (fun q hit =>
    h.outside child q (fun bad => room.space.scratch q ⟨bad,hit⟩))

theorem Visit.localFrame (child : PowerRun r log) :
    Unchanged (byteView s.mem) (byteView (powered c s).mem) (stack u).localFrame := by
  have room := h.cursor.bank.room
  have small : 200 ≤ (stack u).depth := by change _ ≤ 3688;decide
  intro q hit
  refine (h.frame child q (fun bad => Stack.child_local room.space.room small q ⟨bad,hit⟩)
    (fun bad => room.space.scratch q
      ⟨Stack.local_in room.space.room q hit,(Accumulator.temporary_info room).1.inside q bad⟩)).trans ?_
  refine (h.linkFrame q (fun bad => Stack.link_local room.space.room q ⟨bad,hit⟩)).trans ?_
  rw [h.ready.2.1]

theorem Visit.bank (child : PowerRun r log) : Clear.Bank l v p u (powered c s) := by
  apply h.cursor.bank.move (h.saved child)
  intro off small
  exact h.cursor.bank.room.localWord (h.localFrame child) off (by omega)

#print axioms Visit.localFrame
#print axioms Visit.bank
#print axioms Visit.regions
#print axioms Visit.result
#print axioms Visit.frame
#print axioms Visit.outside
#print axioms Visit.progress
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
