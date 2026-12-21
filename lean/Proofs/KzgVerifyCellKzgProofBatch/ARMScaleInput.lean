import Proofs.KzgFrPow.ARMQualified
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleEnter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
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

attribute [local irreducible] args tested

theorem Visit.inputFrame (h : Visit c l v p y es u i s) :
    Layout.StackOnly (stack u) s.mem (entered c s).mem := by
  change Layout.StackOnly (stack u) s.mem (args (tested s)).mem
  rw [h.ready.2.1]
  exact fun _ _ => rfl

theorem Visit.inputs (h : Visit c l v p y es u i s) :
    Scaling.Progress l v y es i (entered c s).mem := by
  have room := h.cursor.bank.room
  exact h.cursor.progress.move room (fun q hit _ => h.inputFrame q (fun bad => room.space.scratch q ⟨bad,hit⟩))

open Crypto.Kzg.FrPow.ARM64 (exponentAt exponentRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem raw (s : State) (p : Address) :
    (readLimbs s.mem p).value = BatchInverse.residue s.mem p := by
  rfl

theorem Visit.exp (h : Visit c l v p y es u i s) :
    exponentAt (entered c s) = FrPow.ExponentWords.ofNat 64 := by
  rw [exponentAt,raw,exponentRegion,h.fields.2.1]
  exact congrArg FrPow.ExponentWords.ofNat h.inputs.exp

#print axioms Visit.inputFrame
#print axioms Visit.inputs
#print axioms raw
#print axioms Visit.exp
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
