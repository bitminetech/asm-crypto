import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateSummand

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

variable (h : Summand c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] total

theorem Summand.fields :
    (addEntry c s).readReg64 .x0 = (Accumulator.cell l v j).base ∧
    (addEntry c s).readReg64 .x1 = (temp l v u).base ∧
    (addEntry c s).readReg64 .x2 = (Sum.sumSlot u).base ∧
    (addEntry c s).sp = (stack u).body ∧
    (addEntry c s).readReg64 .lr = CellRoutine.link 4 (call .add) c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  exact ⟨a,b,d,keep.1.trans h.term.bank.sp,rfl⟩


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

theorem Summand.space :
    (Sum.sumSlot u).Valid ∧ Crypto.BlsMillerLoop.Within (Sum.sumSlot u) (stack u).full ∧
    (Sum.sumSlot u).Disjoint (l.scratch v) := by
  have space := h.term.bank.room.space
  have valid := Stack.local_valid space.room
  have fit : 112 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 240; decide
  have inside : Crypto.BlsMillerLoop.Within (Sum.sumSlot u) (stack u).full :=
    fun q hit => Stack.local_in space.room q (regionSlice_inside _ _ _ valid fit q hit)
  exact ⟨regionSlice_valid _ _ _ valid fit,inside,fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩⟩

theorem Summand.altered :
    (addEntry c s).mem = s.mem := by
  have mem (b : CellRoutine.Call) (z : State) : (Calls.entered b c.base z).mem = z.mem := by
    rfl
  unfold addEntry launch
  rw [mem,h.ready.2.1]

attribute [local irreducible] addEntry

theorem Summand.scratch : Unchanged s.mem (addEntry c s).mem (l.scratch v) := by
  rw [h.altered]; exact fun _ _ => rfl

theorem Summand.input :
    Accumulator.Work l v y es i j sum coeff (addEntry c s).mem :=
  h.term.data.keep h.term.bank.room h.scratch

theorem Summand.value :
    BatchInverse.residue (addEntry c s).mem (temp l v u).base =
      FrInverse.encodeValue ((coeff[j]'(h.term.lt.trans_eq h.input.row.len.symm)) * h.input.row.power) := by
  exact (congrArg (fun m => BatchInverse.residue m (temp l v u).base) h.altered).trans h.term.value

#print axioms Summand.fields
#print axioms Summand.space
#print axioms Summand.altered
#print axioms Summand.scratch
#print axioms Summand.input
#print axioms Summand.value
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
