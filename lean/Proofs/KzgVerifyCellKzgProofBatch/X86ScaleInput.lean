import Proofs.KzgFrPow.X86Equal
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleEnter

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
      (stack u).child (CellRoutine.link 5 (call c.adx .pow) c.base) := by
    change _ = (args (tested s)).mem.writeSize .q ((stack u).body - 8#64) _
    rw [← h.fields.2.2.2.1]
    unfold entered launch
    rfl
  rw [mem,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ link q away

#print axioms Visit.linkFrame

theorem Visit.inputFrame (h : Visit c l v p y es u i s) :
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (entered c s).mem) := by
  intro q free
  refine (h.linkFrame q (fun hit => free (Stack.link_in h.cursor.bank.room.space.room q hit))).trans ?_
  rw [h.ready.2.1]

theorem Visit.inputs (h : Visit c l v p y es u i s) :
    Scaling.Progress l v y es i (byteView (entered c s).mem) := by
  have room := h.cursor.bank.room
  exact h.cursor.progress.move room (fun q hit _ => h.inputFrame q (fun bad => room.space.scratch q ⟨bad,hit⟩))

open Crypto.Kzg.FrPow.X86_64 (exponentAt exponentInput)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

theorem raw (s : Cpu) (p : Address) :
    (readLimbs s.mem p).value = BatchInverse.residue (byteView s.mem) p := by
  simp only [BatchInverse.residue,readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs]

theorem Visit.exp (h : Visit c l v p y es u i s) :
    exponentAt (entered c s) = FrPow.ExponentWords.ofNat 64 := by
  rw [exponentAt,raw,exponentInput,h.fields.2.1]
  exact congrArg FrPow.ExponentWords.ofNat h.inputs.exp

#print axioms Visit.inputFrame
#print axioms Visit.inputs
#print axioms raw
#print axioms Visit.exp
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
