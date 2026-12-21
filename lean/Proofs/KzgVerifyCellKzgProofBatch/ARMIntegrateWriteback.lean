import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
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

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

attribute [local irreducible] added total addEntry

theorem AddSite.word (a : Nat) (small : a ≤ 104) :
    (added c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) =
    s.mem.read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have room := h.visit.term.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : a + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 240; omega
  have same : Unchanged s.mem (added c s).mem (regionSlice (stack u).localFrame a 8) := by
    intro q hit
    have sep : ¬(Sum.sumSlot u).Contains q := by
      intro bad
      exact regionSlices_disjoint _ a 8 112 32 valid (by omega) (by change _ ≤ 240;decide) q ⟨hit,bad⟩
    refine (h.effect.2.stable q sep).trans ?_
    rw [h.visit.altered]
  exact keep_word same (regionSlice_valid _ _ _ valid fit)

theorem AddSite.bank : Clear.Bank l v p u (added c s) :=
  h.visit.term.bank.move h.saved.1 (fun a small => h.word a (by omega))

theorem AddSite.number : (added c s).mem.read64 ((added c s).sp + 96#64) = BitVec.ofNat 64 j := by
  refine Eq.trans ?_ h.visit.term.number
  rw [h.returned.2,h.visit.term.bank.sp]
  exact h.word 96 (by decide)

theorem AddSite.dest : slotAddr (added c s) = (Accumulator.cell l v j).base := by
  rw [slotAddr,h.saved.2.2,h.number]
  exact Accumulator.slot_base _ _

theorem AddSite.destInfo :
    (Accumulator.cell l v j).Valid ∧ (Sum.sumSlot u).Disjoint (Accumulator.cell l v j) := by
  have r := h.visit.term.bank.room
  have info := Accumulator.location r h.visit.term.lt
  exact ⟨info.1,fun q hit => h.visit.space.2.2 q ⟨hit.1,(Accumulator.usable r).inside q (info.2 q hit.2)⟩⟩

#print axioms AddSite.word
#print axioms AddSite.bank
#print axioms AddSite.number
#print axioms AddSite.dest
#print axioms AddSite.destInfo
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
