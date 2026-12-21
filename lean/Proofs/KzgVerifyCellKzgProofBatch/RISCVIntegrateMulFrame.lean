import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateMulSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : MulSite c l v p y es u i j sum coeff s)
include h

attribute [local irreducible] multiplied mulBase
theorem MulSite.stack_eq :
    stackRegion (mulEntry c s) = Crypto.HMACSHA256.stackRegion (stack u).child 80 := by
  unfold stackRegion Crypto.Kzg.FrMul.RISCV64.savedStack
  rw [h.factor.fields.2.2.2.1]
  simp [Stack.child,stack,Crypto.HMACSHA256.stackRegion]

#print axioms MulSite.stack_eq

theorem MulSite.frame (q : Address) (apart : ¬(temp l v u).Contains q)
    (child : ¬(Crypto.HMACSHA256.stackRegion (stack u).child 80).Contains q)
    :
    (multiplied c s).mem.cells q = (mulEntry c s).mem.cells q :=
  h.written.2 q apart (by rw [h.stack_eq]; exact child)

theorem MulSite.data :
    Accumulator.Work l v y es i j sum coeff (multiplied c s).mem := by
  have r := h.factor.tick.bank.room
  apply h.factor.inputs.keep r
  have valid := Stack.local_valid r.space.room
  have fit : 144 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 288; decide
  have depth : 80 ≤ (stack u).depth := by change _ ≤ 3776; decide
  intro q hit
  exact h.frame q (fun bad => r.space.scratch q
    ⟨Stack.local_in r.space.room q (regionSlice_inside _ _ _ valid fit q bad),hit⟩)
    (fun bad => r.space.scratch q ⟨Stack.child_in r.space.room depth q bad,hit⟩)

theorem MulSite.localWord (a : Nat) (fit : a + 8 ≤ 288)
    (sep : a + 8 ≤ 144 ∨ 144 + 32 ≤ a) :
    (multiplied c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) =
    (mulEntry c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have r := h.factor.tick.bank.room
  have valid := Stack.local_valid r.space.room
  have small : a + 8 ≤ (stack u).localFrame.bytes := fit
  have same : Unchanged (mulEntry c s).mem (multiplied c s).mem
      (regionSlice (stack u).localFrame a 8) := by
    intro q hit
    have localHit := regionSlice_inside _ _ _ valid small q hit
    have depth : 80 ≤ (stack u).depth := by change _ ≤ 3776; decide
    refine h.frame q ?_ (fun bad => Stack.child_local r.space.room depth q ⟨bad,localHit⟩)
    intro bad
    rcases sep with lt|gt
    · exact regionSlices_disjoint _ _ _ _ _ valid lt (by change 144 + 32 ≤ 288;decide) q ⟨hit,bad⟩
    · exact regionSlices_disjoint _ _ _ _ _ valid gt small q ⟨bad,hit⟩
  exact keep_word same (regionSlice_valid _ _ _ valid small)

#print axioms MulSite.frame
#print axioms MulSite.data
#print axioms MulSite.localWord
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
