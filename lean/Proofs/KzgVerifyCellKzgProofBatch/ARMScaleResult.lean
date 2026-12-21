import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)

open Crypto.Kzg.FrPow.ARM64 (scratchRegion resultRegion baseRegion resultValue inputValue)
open Crypto.HMACSHA256 (stackRegion)
open BatchInverse (residue)
open FrInverse (encodeValue decode_encodeValue)
open EthLib.Cryptography.Bls (Fr)
attribute [local irreducible] args tested powered
variable {r : Request c s} {log : Events}
variable (h : Visit c l v p y es u i s)
include h

theorem Visit.regions :
    (baseRegion (entered c s)).base = (Shifts.cell l v i).base ∧
    resultRegion (entered c s) = Accumulator.temporary l v ∧
    scratchRegion (entered c s) = stackRegion (stack u).child 192 := by
  obtain ⟨src,_,out,sp,_⟩ := h.fields
  refine ⟨src,?_,?_⟩
  · rw [resultRegion,out];rfl
  · rw [scratchRegion,sp];simp [Stack.child,Entrance.stack]

theorem Visit.result (child : PowerRun r log) :
    residue (powered c s).mem (Accumulator.temporary l v).base =
      encodeValue ((y.shifts[i]'(h.lt.trans_eq h.cursor.progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64)) := by
  have value := child.result.raw
  unfold resultValue inputValue at value
  rw [raw,raw,h.regions.1,h.regions.2.1,h.exp,h.inputs.source.shift i
    (h.lt.trans_eq h.inputs.source.batch.shifts.symm),decode_encodeValue] at value
  rw [← Scaling.pow64]
  exact value

theorem Visit.frame (child : PowerRun r log) (q : Address)
    (free : ¬(stackRegion (stack u).child 192).Contains q)
    (away : ¬(Accumulator.temporary l v).Contains q) :
    (powered c s).mem.cells q = (entered c s).mem.cells q := by
  have kept := child.result.frame q
  rw [h.regions.2.1,h.regions.2.2] at kept
  exact kept free away

theorem Visit.outside (child : PowerRun r log) (q : Address)
    (free : ¬(stack u).full.Contains q) (away : ¬(Accumulator.temporary l v).Contains q) :
    (powered c s).mem.cells q = s.mem.cells q := by
  have small : 192 ≤ (stack u).depth := by change _ ≤ 3856;decide
  exact (h.frame child q (fun bad => free (Stack.child_in h.cursor.bank.room.space.room small q bad))
    away).trans (h.inputFrame q free)

theorem Visit.progress (child : PowerRun r log) :
    Scaling.Progress l v y es i (powered c s).mem := by
  have room := h.cursor.bank.room
  exact h.cursor.progress.move room (fun q hit =>
    h.outside child q (fun bad => room.space.scratch q ⟨bad,hit⟩))

theorem Visit.localFrame (child : PowerRun r log) :
    Unchanged s.mem (powered c s).mem (stack u).localFrame := by
  have room := h.cursor.bank.room
  have small : 192 ≤ (stack u).depth := by change _ ≤ 3856;decide
  intro q hit
  refine (h.frame child q (fun bad => Stack.child_local room.space.room small q ⟨bad,hit⟩)
    (fun bad => room.space.scratch q
      ⟨Stack.local_in room.space.room q hit,(Accumulator.temporary_info room).1.inside q bad⟩)).trans ?_
  change (args (tested s)).mem.cells q = _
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
