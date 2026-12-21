import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegratePaired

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

open VerifyBlobKzgProofBatch.ARM64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total


open Crypto.HMACSHA256 (regionSlice_inside)
variable {head mul mid add write tail : Events}

theorem MulSite.outside (h : MulSite c l v p y es u i j sum coeff s) (q : Address)
    (free : ¬(stack u).full.Contains q) (away : ¬(Accumulator.temporary l v).Contains q) :
    (multiplied c s).mem.cells q = s.mem.cells q := by
  have room := h.factor.tick.bank.room
  refine (h.frame q away).trans ?_
  rw [h.factor.altered]
  exact room.localWrite _ 96#64 _ (by decide) q free

theorem AddSite.outside (h : AddSite c l v p y es u i j sum coeff s)
    (grant : CopyAccess (added c s)) (q : Address)
    (free : ¬(stack u).full.Contains q) (away : ¬(Accumulator.area l v).Contains q) :
    (placed (added c s)).mem.cells q = s.mem.cells q := by
  have r := h.bank.room
  have store := Totals.copy_result (added c s).mem (Sum.sumSlot u)
    (Accumulator.cell l v j) h.destInfo.1 rfl
  rw [h.memory grant]
  refine (store.frame q (fun bad => away ((Accumulator.location r h.visit.term.lt).2 q bad))).trans
    ((h.effect.2.stable q (fun bad => free (h.visit.space.2.1 q bad))).trans ?_)
  rw [h.visit.altered]

theorem Turn.outside (h : Turn c l v p y es u i j sum coeff s head mul mid add write tail)
    (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Accumulator.area l v).Contains q) (temp : ¬(Accumulator.temporary l v).Contains q) :
    (next c s).mem.cells q = s.mem.cells q := by
  unfold next writeback
  refine Eq.trans ?_ ((h.last.outside h.permit.last.store.write q free away).trans
    (h.first.outside q free temp))
  rw [(advance_effect _).2.1]

#print axioms MulSite.outside
#print axioms AddSite.outside
#print axioms Turn.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
