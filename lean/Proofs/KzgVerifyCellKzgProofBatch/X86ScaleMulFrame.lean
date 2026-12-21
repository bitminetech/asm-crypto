import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleMulSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] mulArgs mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : MulSite c l v p y es u i s)
include h

attribute [local irreducible] multiplied mulBase
theorem MulSite.stack_eq :
    scratchRegion (mulEntry c s) = Crypto.HMACSHA256.stackRegion (stack u).child 40 := by
  unfold scratchRegion Crypto.Kzg.FrMul.X86_64.savedBase
  rw [h.factor.fields.2.2.2.1]
  rfl

#print axioms MulSite.stack_eq

theorem MulSite.frame (q : Address) (apart : ¬(Scaling.cell l v i).Contains q)
    (child : ¬(Crypto.HMACSHA256.stackRegion (stack u).child 40).Contains q)
    :
    (byteView (multiplied c s).mem).cells q = (byteView (mulEntry c s).mem).cells q :=
  h.written.2 q apart (by rw [h.stack_eq]; exact child)

theorem MulSite.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Scaling.cell l v i).Contains q) :
    (byteView (multiplied c s).mem).cells q = (byteView s.mem).cells q := by
  have depth : 40 ≤ (stack u).depth := by change _ ≤ 3688;decide
  refine (h.frame q away (fun bad => free (Stack.child_in h.factor.tick.bank.room.space.room depth q bad))).trans ?_
  exact h.factor.altered q (fun bad => free (Stack.link_in h.factor.tick.bank.room.space.room q bad))

theorem MulSite.data : Scaling.Progress l v y es (i+1) (byteView (multiplied c s).mem) := by
  have r := h.factor.tick.bank.room
  exact h.factor.tick.progress.advance h.factor.tick.lt r h.written.1
    (fun q hit => h.outside q (fun bad => r.space.scratch q ⟨bad,hit⟩))

theorem MulSite.localFrame :
    Unchanged (byteView s.mem) (byteView (multiplied c s).mem) (stack u).localFrame := by
  have room := h.factor.tick.bank.room
  have depth : 40 ≤ (stack u).depth := by change _ ≤ 3688;decide
  intro q hit
  refine (h.frame q (fun bad => room.space.scratch q ⟨Stack.local_in room.space.room q hit,
    (Columns.usable room.space.valid room.ready 8 (by decide)).inside q
      ((Scaling.location room h.factor.tick.lt).2 q bad)⟩)
    (fun bad => Stack.child_local room.space.room depth q ⟨bad,hit⟩)).trans ?_
  exact h.factor.altered q (fun bad => Stack.link_local room.space.room q ⟨bad,hit⟩)

theorem MulSite.bank {log : Events} (ran : VerifyBlobKzgProofBatch.X86_64.Multiply.Run h.child log) :
    Clear.Bank l v p u (multiplied c s) := by
  apply h.factor.tick.bank.move (h.saved ran)
  intro off small
  exact h.factor.tick.bank.room.localWord h.localFrame off (by omega)

#print axioms MulSite.frame
#print axioms MulSite.outside
#print axioms MulSite.data
#print axioms MulSite.localFrame
#print axioms MulSite.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
