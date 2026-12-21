import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleMulSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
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

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] mulArgs mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : MulSite c l v p y es u i s)
include h

attribute [local irreducible] multiplied mulBase

theorem MulSite.frame (q : Address) (apart : ¬(Scaling.cell l v i).Contains q)
    :
    (multiplied c s).mem.cells q = (mulEntry c s).mem.cells q :=
  h.written.2 q apart

theorem MulSite.outside (q : Address) (_free : ¬(stack u).full.Contains q)
    (away : ¬(Scaling.cell l v i).Contains q) :
    (multiplied c s).mem.cells q = s.mem.cells q := by
  refine (h.frame q away).trans ?_
  rw [h.factor.altered]

theorem MulSite.data : Scaling.Progress l v y es (i+1) (multiplied c s).mem := by
  have r := h.factor.tick.bank.room
  exact h.factor.tick.progress.advance h.factor.tick.lt r h.written.1
    (fun q hit => h.outside q (fun bad => r.space.scratch q ⟨bad,hit⟩))

theorem MulSite.localFrame :
    Unchanged s.mem (multiplied c s).mem (stack u).localFrame := by
  have room := h.factor.tick.bank.room
  intro q hit
  refine (h.frame q (fun bad => room.space.scratch q ⟨Stack.local_in room.space.room q hit,
    (Columns.usable room.space.valid room.ready 8 (by decide)).inside q
      ((Scaling.location room h.factor.tick.lt).2 q bad)⟩)).trans ?_
  rw [h.factor.altered]

theorem MulSite.bank {log : Events} (ran : VerifyBlobKzgProofBatch.ARM64.Multiply.Run h.child log) :
    Clear.Bank l v p u (multiplied c s) := by
  apply h.factor.tick.bank.move (h.saved ran).1
  intro off small
  exact h.factor.tick.bank.room.localWord h.localFrame off (by omega)

#print axioms MulSite.frame
#print axioms MulSite.outside
#print axioms MulSite.data
#print axioms MulSite.localFrame
#print axioms MulSite.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
