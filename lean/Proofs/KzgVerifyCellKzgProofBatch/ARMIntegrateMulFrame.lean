import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateMulSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : MulSite c l v p y es u i j sum coeff s)
include h

attribute [local irreducible] multiplied mulBase

theorem MulSite.frame (q : Address) (apart : ¬(temp l v u).Contains q)
    :
    (multiplied c s).mem.cells q = (mulEntry c s).mem.cells q :=
  h.written.2 q apart

theorem MulSite.data :
    Accumulator.Work l v y es i j sum coeff (multiplied c s).mem := by
  have r := h.factor.tick.bank.room
  exact h.factor.inputs.move r (fun q _ away => h.frame q away)

theorem MulSite.localWord (a : Nat) (fit : a + 8 ≤ 240)
    :
    (multiplied c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) =
    (mulEntry c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have r := h.factor.tick.bank.room
  have valid := Stack.local_valid r.space.room
  have small : a + 8 ≤ (stack u).localFrame.bytes := fit
  have same : Unchanged (mulEntry c s).mem (multiplied c s).mem
      (regionSlice (stack u).localFrame a 8) := by
    intro q hit
    have localHit := regionSlice_inside _ _ _ valid small q hit
    exact h.frame q (fun bad => r.space.scratch q
      ⟨Stack.local_in r.space.room q localHit,(Accumulator.temporary_info r).1.inside q bad⟩)
  exact keep_word same (regionSlice_valid _ _ _ valid small)

#print axioms MulSite.frame
#print axioms MulSite.data
#print axioms MulSite.localWord
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
