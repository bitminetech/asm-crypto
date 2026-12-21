import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateCopy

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

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

attribute [local irreducible] added total addEntry
theorem AddSite.pointer :
    (added c s).mem.readSize .q ((added c s).regs.get .rsp + 120#64) =
      (Accumulator.cell l v j).base := by
  have room := h.visit.term.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : 120 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have sep := regionSlices_disjoint _ 120 8 128 32 valid (by decide) (by change _ ≤ 248; decide)
  have same : Unchanged (byteView (total s).mem) (byteView (added c s).mem) (Sum.saved u) := by
    intro q hit
    exact (h.effect.2.stable q (fun bad => sep q ⟨hit,bad⟩)).trans
      (h.visit.linkFrame q (fun bad => Stack.link_local room q
        ⟨bad,regionSlice_inside _ _ _ valid fit q hit⟩))
  rw [h.returned.2,byteView_read64]
  refine (keep_word same (regionSlice_valid _ _ _ valid fit)).trans ?_
  rw [h.visit.ready.2.1,Crypto.X86_64.byteView_write64]
  exact VerifyBlobKzgProofBatch.StackSlots.same _ _ _

#print axioms AddSite.pointer

theorem AddSite.word (a : Nat) (small : a ≤ 112 ∨ a = 192) :
    (byteView (added c s).mem).read64 ((stack u).body + BitVec.ofNat 64 a) =
    (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have room := h.visit.term.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : a + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; omega
  have same : Unchanged (byteView s.mem) (byteView (added c s).mem) (regionSlice (stack u).localFrame a 8) := by
    intro q hit
    have sep : ¬(Sum.sumSlot u).Contains q := by
      intro bad
      rcases small with low|rfl
      · exact regionSlices_disjoint _ a 8 128 32 valid (by omega) (by change _ ≤ 248; decide) q ⟨hit,bad⟩
      · exact regionSlices_disjoint _ 128 32 192 8 valid (by decide) fit q ⟨bad,hit⟩
    refine (h.effect.2.stable q sep).trans ?_
    apply h.visit.altered q (fun bad => Stack.link_local room q
      ⟨bad,regionSlice_inside _ _ _ valid fit q hit⟩)
    intro bad
    rcases small with low|rfl
    · exact regionSlices_disjoint _ a 8 120 8 valid (by omega) (by change _ ≤ 248; decide) q ⟨hit,bad⟩
    · exact regionSlices_disjoint _ 120 8 192 8 valid (by decide) fit q ⟨bad,hit⟩
  exact keep_word same (regionSlice_valid _ _ _ valid fit)

theorem AddSite.bank : Clear.Bank l v p u (added c s) :=
  h.visit.term.bank.move h.saved (fun a small => h.word a (by omega))

theorem AddSite.dest :
    (restored (added c s)).regs.get .rdi = (Accumulator.cell l v j).base :=
  (restore_effect _ h.effect.1.live).2.2.2.trans h.pointer

theorem AddSite.destInfo :
    (Accumulator.cell l v j).Valid ∧ (Sum.sumSlot u).Disjoint (Accumulator.cell l v j) := by
  have r := h.visit.term.bank.room
  have info := Accumulator.location r h.visit.term.lt
  exact ⟨info.1,fun q hit => h.visit.space.2.2 q ⟨hit.1,(Accumulator.usable r).inside q (info.2 q hit.2)⟩⟩

#print axioms AddSite.word
#print axioms AddSite.bank
#print axioms AddSite.dest
#print axioms AddSite.destInfo
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
