import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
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

attribute [local irreducible] args tested
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
theorem Visit.linkFrame (h : Visit c l v p y es u i s) (q : Address)
    (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (entered c s).mem).cells q = (byteView (args (tested s)).mem).cells q := by
  have link : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid h.cursor.bank.room.space.room)
      (by change 3688 + 8 ≤ 3944;decide)
  have mem : (entered c s).mem = (args (tested s)).mem.writeSize .q
      (stack u).child (CellRoutine.link 5 (call c.adx .interpolate) c.base) := by
    change _ = (args (tested s)).mem.writeSize .q ((stack u).body - 8#64) _
    rw [← h.fields.2.2.2.1]
    unfold entered launch
    rfl
  rw [mem,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ link q away

#print axioms Visit.linkFrame

theorem Visit.inputFrame (h : Visit c l v p y es u i s) :
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (entered c s).mem) := by
  have room := h.cursor.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : 192 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  intro q free
  refine (h.linkFrame q (fun hit => free (Stack.link_in room q hit))).trans ?_
  rw [h.ready.2.1,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ (regionSlice_valid _ _ _ valid fit)
    q (fun hit => free (Stack.local_in room q (regionSlice_inside _ _ _ valid fit q hit)))

theorem Visit.source (h : Visit c l v p y es u i s) :
    Accumulator.Source l v y es i (byteView (entered c s).mem) := by
  have r := h.cursor.bank.room
  have same := (r.space.unpublished h.inputFrame).2.1
  have col (j : Nat) (lt : j < 10) := (Columns.usable r.space.valid r.ready j (by omega)).inside
  exact h.cursor.progress.toSource.move r (Nat.le_refl _)
    (fun q hit => same q (col 5 (by decide) q hit))
    (fun q hit => same q (col 7 (by decide) q hit))
    (fun _ _ lt q hit => same q (col 4 (by decide) q (Accumulator.row_inside r lt q hit)))

#print axioms Visit.inputFrame
#print axioms Visit.source
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
