import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands
import Proofs.KzgVerifyCellKzgProofBatch.ARMSumLaunch

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
attribute [local irreducible] launch args located

def sumSlot (u : State) := regionSlice (stack u).localFrame 112 32

theorem Visit.space (h : Visit c l v p y u i s) :
    (sumSlot u).Valid ∧ Crypto.BlsMillerLoop.Within (sumSlot u) (stack u).full ∧
    (sumSlot u).Disjoint (l.scratch v) := by
  have space := h.fetch.bank.room.space
  have valid := Stack.local_valid space.room
  have fit : 112 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 240; decide
  have inside : Crypto.BlsMillerLoop.Within (sumSlot u) (stack u).full :=
    fun q hit => Stack.local_in space.room q (regionSlice_inside _ _ _ valid fit q hit)
  exact ⟨regionSlice_valid _ _ _ valid fit,inside,fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩⟩

theorem Visit.scratch (h : Visit c l v p y u i s) :
    Unchanged s.mem (launch c s).mem (l.scratch v) := by
  have mem : (launch c s).mem = s.mem := by
    unfold launch
    exact h.ready.2.1
  rw [mem]
  exact fun _ _ => rfl

theorem Visit.operands (h : Visit c l v p y u i s) :
    Totals.Operands l v p y i h.index (launch c s).mem :=
  Totals.operands h.fetch.bank.room h.fetch.totals h.fetch.source h.fetch.lt rfl h.scratch

#print axioms Visit.space
#print axioms Visit.scratch
#print axioms Visit.operands
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
