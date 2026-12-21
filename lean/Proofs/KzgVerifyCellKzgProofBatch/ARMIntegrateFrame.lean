import Proofs.KzgVerifyCellKzgProofBatch.InterpolationBuffer
import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationKeep
import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateInput

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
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
open Crypto.HMACSHA256 (stackRegion)
variable {r : Request c s} {log : Events}
attribute [local irreducible] entered target

theorem Visit.regions (h : Visit c l v p y es u i s) :
    Crypto.Kzg.Interpolate.ARM64.poly (entered c s) = (CellRow.make l v i).poly ∧
    Crypto.Kzg.Interpolate.ARM64.table (entered c s) = Accumulator.roots l v ∧
    Crypto.Kzg.Interpolate.ARM64.shiftInput (entered c s) = Shifts.cell l v i ∧
    Crypto.Kzg.Interpolate.ARM64.inverseSlot (entered c s) = Accumulator.inverse l v ∧
    Crypto.Kzg.Interpolate.ARM64.frame (entered c s) = stackRegion (stack u).child 464 := by
  obtain ⟨dst,shift,work,sp,_⟩ := h.fields
  unfold Crypto.Kzg.Interpolate.ARM64.poly Crypto.Kzg.Interpolate.ARM64.inverseSlot Crypto.Kzg.Interpolate.ARM64.table
    Crypto.Kzg.Interpolate.ARM64.shiftInput Crypto.Kzg.Interpolate.ARM64.frame
  rw [dst,shift,work,sp]
  refine ⟨rfl,?_,rfl,?_,?_⟩
  · change Crypto.Kzg.RootsOfUnity.outputRegion _ 64 = ⟨l.work + 266344#64 + 0#64,2048⟩
    rw [BitVec.add_zero,BitVec.add_assoc]; rfl
  · change (⟨(l.work + 8 + 266336#64) + 2048#64,32⟩ : Region) = ⟨(l.work + 266344#64) + 2048#64,32⟩
    rw [BitVec.add_assoc l.work 8]; rfl
  · simp [Stack.child,Entrance.stack]

theorem Visit.complete (h : Visit c l v p y es u i s) (child : Run r log t) :
    Crypto.Kzg.Interpolate.Complete (CellRow.make l v i).poly (Accumulator.roots l v)
      (Shifts.cell l v i) (Accumulator.inverse l v) (entered c s).mem t.mem := by
  have result := child.returned.value
  obtain ⟨dst,table,input,inv,_⟩ := h.regions
  rwa [dst,table,input,inv] at result

def Request.holds (r : Request c s) (q : Address) :=
  Crypto.Kzg.ComputeCells.ARM64.Holds r.env.memory q

theorem Visit.kept (h : Visit c l v p y es u i s) (child : Run r log t) (q : Address)
    (held : r.holds q) (free : ∀ d ≤ (stack u).depth, ¬(stackRegion (stack u).child d).Contains q)
    (miss : ¬(Accumulator.buffer l v).Contains q) (away : ¬(CellRow.make l v i).poly.Contains q) :
    t.mem.cells q = (entered c s).mem.cells q := by
  have clean : ¬(Crypto.Kzg.Interpolate.ARM64.fullScope (Integrate.target c) r.child.cpu).exclusive q := by
    rw [r.cpu]
    obtain ⟨dst,table,_,inv,frame⟩ := h.regions
    obtain ⟨left,right⟩ := Accumulator.subregions h.cursor.bank.room
    rintro ((bad|bad|bad)|bad)
    · rw [frame] at bad
      exact free 464 (by change _ ≤ 3856;decide) bad
    · rw [table] at bad
      exact miss (left q bad)
    · rw [dst] at bad
      exact away bad
    · rw [inv] at bad
      exact miss (right q bad)
  have kept := child.native.keeps held clean
  rw [r.cpu] at kept
  exact kept

theorem Visit.frame (h : Visit c l v p y es u i s) (child : Run r log t)
    (held : ∀ q, (stack u).full.Contains q ∨ (l.scratch v).Contains q → r.holds q) :
    Accumulator.Frame l v (stack u) i (entered c s).mem t.mem :=
  ⟨h.lt,fun q hit => h.kept child q (held q hit)⟩

#print axioms Visit.regions
#print axioms Visit.complete
#print axioms Visit.kept
#print axioms Visit.frame
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
