import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands
import Proofs.KzgVerifyCellKzgProofBatch.X86SumLaunch

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
attribute [local irreducible] launch args located

def sumSlot (u : Cpu) := regionSlice (stack u).localFrame 128 32

theorem Visit.space (h : Visit c l v p y u i s) :
    (sumSlot u).Valid ∧ Crypto.BlsMillerLoop.Within (sumSlot u) (stack u).full ∧
    (sumSlot u).Disjoint (l.scratch v) := by
  have space := h.fetch.bank.room.space
  have valid := Stack.local_valid space.room
  have fit : 128 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have inside : Crypto.BlsMillerLoop.Within (sumSlot u) (stack u).full :=
    fun q hit => Stack.local_in space.room q (regionSlice_inside _ _ _ valid fit q hit)
  exact ⟨regionSlice_valid _ _ _ valid fit,inside,fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩⟩

def saved (u : Cpu) := regionSlice (stack u).localFrame 120 8

theorem Visit.launched (h : Visit c l v p y u i s) (q : Address)
    (away : ¬(stack u).returnSlot.Contains q) (free : ¬(saved u).Contains q) :
    (byteView (launch c s).mem).cells q = (byteView s.mem).cells q := by
  have link : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid h.fetch.bank.room.space.room)
      (by change 3688 + 8 ≤ 3944;decide)
  have localOK : (saved u).Valid := regionSlice_valid _ _ _
    (Stack.local_valid h.fetch.bank.room.space.room) (by change 120 + 8 ≤ 248; decide)
  have mem : (launch c s).mem = (args (located s)).mem.writeSize .q
      (stack u).child (CellRoutine.link 5 call c.base) := by
    change _ = (args (located s)).mem.writeSize .q ((stack u).body - 8#64) _
    rw [← h.fields.2.2.2.1]
    unfold launch
    rfl
  rw [mem,h.ready.2.1,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_write64]
  refine (Crypto.BlsPairingCheck.outside_store _ _ link q away).trans ?_
  exact Crypto.BlsPairingCheck.outside_store _ _ localOK q free

#print axioms Visit.launched

theorem Visit.scratch (h : Visit c l v p y u i s) :
    Unchanged (byteView s.mem) (byteView (launch c s).mem) (l.scratch v) := by
  have space := h.fetch.bank.room.space
  intro q hit
  apply h.launched
  · exact fun bad => space.scratch q ⟨Stack.link_in space.room q bad,hit⟩
  · intro bad
    have inside := regionSlice_inside (stack u).localFrame 120 8 (Stack.local_valid space.room)
      (by change _ ≤ 248;decide) q bad
    exact space.scratch q ⟨Stack.local_in space.room q inside,hit⟩

theorem Visit.operands (h : Visit c l v p y u i s) :
    Totals.Operands l v p y i h.index (byteView (launch c s).mem) :=
  Totals.operands h.fetch.bank.room h.fetch.totals h.fetch.source h.fetch.lt rfl h.scratch

#print axioms Visit.space
#print axioms Visit.scratch
#print axioms Visit.operands
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
