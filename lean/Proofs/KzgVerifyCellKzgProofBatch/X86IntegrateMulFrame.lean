import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateMulSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : MulSite c l v p y es u i j sum coeff s)
include h

attribute [local irreducible] multiplied mulBase
theorem MulSite.stack_eq :
    scratchRegion (mulEntry c s) = Crypto.HMACSHA256.stackRegion (stack u).child 40 := by
  unfold scratchRegion Crypto.Kzg.FrMul.X86_64.savedBase
  rw [h.factor.fields.2.2.2.1]
  rfl

#print axioms MulSite.stack_eq

theorem MulSite.frame (q : Address) (apart : ¬(temp l v u).Contains q)
    (child : ¬(Crypto.HMACSHA256.stackRegion (stack u).child 40).Contains q)
    :
    (byteView (multiplied c s).mem).cells q = (byteView (mulEntry c s).mem).cells q :=
  h.written.2 q apart (by rw [h.stack_eq]; exact child)

theorem MulSite.data :
    Accumulator.Work l v y es i j sum coeff (byteView (multiplied c s).mem) := by
  have r := h.factor.tick.bank.room
  apply h.factor.inputs.keep r
  have valid := Stack.local_valid r.space.room
  have fit : 160 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have depth : 40 ≤ (stack u).depth := by change _ ≤ 3688; decide
  intro q hit
  exact h.frame q (fun bad => r.space.scratch q
    ⟨Stack.local_in r.space.room q (regionSlice_inside _ _ _ valid fit q bad),hit⟩)
    (fun bad => r.space.scratch q ⟨Stack.child_in r.space.room depth q bad,hit⟩)

theorem MulSite.localWord (a : Nat) (fit : a + 8 ≤ 248)
    (sep : a + 8 ≤ 160 ∨ 160 + 32 ≤ a) :
    (byteView (multiplied c s).mem).read64 ((stack u).body + BitVec.ofNat 64 a) =
    (byteView (mulEntry c s).mem).read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have r := h.factor.tick.bank.room
  have valid := Stack.local_valid r.space.room
  have small : a + 8 ≤ (stack u).localFrame.bytes := fit
  have same : Unchanged (byteView (mulEntry c s).mem) (byteView (multiplied c s).mem)
      (regionSlice (stack u).localFrame a 8) := by
    intro q hit
    have localHit := regionSlice_inside _ _ _ valid small q hit
    have depth : 40 ≤ (stack u).depth := by change _ ≤ 3688; decide
    refine h.frame q ?_ (fun bad => Stack.child_local r.space.room depth q ⟨bad,localHit⟩)
    intro bad
    rcases sep with lt|gt
    · exact regionSlices_disjoint _ _ _ _ _ valid lt (by change 160 + 32 ≤ 248;decide) q ⟨hit,bad⟩
    · exact regionSlices_disjoint _ _ _ _ _ valid gt small q ⟨bad,hit⟩
  exact keep_word same (regionSlice_valid _ _ _ valid small)

#print axioms MulSite.frame
#print axioms MulSite.data
#print axioms MulSite.localWord
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
