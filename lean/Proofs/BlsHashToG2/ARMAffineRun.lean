import Proofs.BlsHashToG2.ARMAffineSetup
import Proofs.BlsHashToG2.Advance
import Proofs.BlsHashToG2Point.ARMRetain

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Affine.ARM64.HashCaller

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsHashToG2 (Packing Hashed Computed coords)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G2)

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64}
  {s t : Arm64.State} {log : List InstructionObservation} {q : G2} {m : Arm64.Memory}

structure Run (h : Ready l top base s) (log : List InstructionObservation) (t : Arm64.State) : Prop where
  path : LinkedExecution (imageAt base) s log t
  result : SerialResult h.invoke t

variable {h : Ready l top base s}

theorem Run.access (r : Run h log t) : Retained s.mem t.mem :=
  linked_retained r.path

theorem Run.effect (r : Run h log t) (e : Hashed l top 3296 m s.mem) :
    Hashed l top 3296 m t.mem ∧ Same s.mem t.mem (stackRegion top 96) := by
  apply h.geometry.affine_effect r.access _ e
  intro p out stk
  rw [← h.output] at out
  rw [← h.frameEq] at stk
  exact r.result.outside p out stk

theorem Run.coords_eq (r : Run h log t) :
    coords t.mem (savedAt top 288) = BlsG2Affine.reference (BlsG2Double.readPoint s.mem l.temp) := by
  have v : outputValue s t = BlsG2Affine.reference (inputPoint s) := r.result.value
  rw [h.value] at v
  have zero : (Operand.output 0).address (layout s) = savedAt top 288 := by
    change s.readReg64 .x1 + 0#64 = _
    rw [BitVec.add_zero,h.second]
  have next : (Operand.output 1).address (layout s) = savedAt top 288 + 96#64 := by
    change s.readReg64 .x1 + 96#64 = _
    rw [h.second]
  simp only [outputValue,read,zero,next] at v
  exact v

theorem Run.packed (r : Run h log t) (e : Hashed l top 3296 m s.mem)
    (v : Computed l s.mem q) (finite : q.isInfinity = false) :
    Packing l top 3296 288 0 m t.mem :=
  Packing.start v h.geometry.fits finite r.coords_eq (r.effect e).1

theorem pair (a : Ready l top base s) (b : Ready l top base t)
    (same : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v e, List.length e ≤ instructionBound ∧ Run a e u ∧ Run b e v := by
  have first := a.first.trans b.first.symm
  have second := a.second.trans b.second.symm
  have stack := a.stack.trans b.stack.symm
  obtain ⟨u,v,e,len,p,r,i,j⟩ := paired a.invoke b.invoke ⟨stack,first,second,same⟩
  exact ⟨u,v,e,len,⟨p,i⟩,⟨r,j⟩⟩

#print axioms Run.access
#print axioms Run.effect
#print axioms Run.coords_eq
#print axioms Run.packed
#print axioms pair

end Crypto.BlsG2Affine.ARM64.HashCaller
