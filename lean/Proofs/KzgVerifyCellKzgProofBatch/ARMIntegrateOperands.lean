import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateFactor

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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Kzg.FrMul.ARM64 (leftRegion rightRegion resultRegion)
variable (h : Factor c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] product

theorem Factor.fields :
    (mulEntry c s).readReg64 .x0 = (Accumulator.factor l v i j).base ∧
    (mulEntry c s).readReg64 .x1 = (Powers.cell l v i).base ∧
    (mulEntry c s).readReg64 .x2 = (temp l v u).base ∧
    (mulEntry c s).sp = (stack u).body ∧
    (mulEntry c s).readReg64 .lr = CellRoutine.link 4 (call .mul) c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  exact ⟨a,b,d,keep.1.trans h.tick.bank.sp,rfl⟩


theorem Factor.altered :
    (mulEntry c s).mem = s.mem.write64 ((stack u).body + 96#64) (BitVec.ofNat 64 j) := by
  have mem (b : CellRoutine.Call) (z : State) : (Calls.entered b c.base z).mem = z.mem := by
    rfl
  unfold mulEntry launch
  rw [mem,h.ready.2.1]

attribute [local irreducible] mulEntry

theorem Factor.inputs :
    Accumulator.Work l v y es i j sum coeff (mulEntry c s).mem := by
  have r := h.tick.bank.room
  apply h.tick.data.keep r
  rw [h.altered]
  exact (r.space.unpublished (r.localWrite _ 96#64 _ (by decide))).2.1

theorem Factor.regions :
    leftRegion (mulEntry c s) = Accumulator.factor l v i j ∧
    rightRegion (mulEntry c s) = Powers.cell l v i ∧
    resultRegion (mulEntry c s) = temp l v u := by
  obtain ⟨a,b,d,_⟩ := h.fields
  exact ⟨congrArg (fun q => (⟨q,32⟩ : Region)) a,congrArg (fun q => (⟨q,32⟩ : Region)) b,
    congrArg (fun q => (⟨q,32⟩ : Region)) d⟩

#print axioms Factor.fields
#print axioms Factor.altered
#print axioms Factor.inputs
#print axioms Factor.regions
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
