import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateSummand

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

variable (h : Summand c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] total

theorem Summand.fields :
    (addEntry c s).regs.get .rdi = (Accumulator.cell l v j).base ∧
    (addEntry c s).regs.get .rsi = (temp l v u).base ∧
    (addEntry c s).regs.get .rdx = (Sum.sumSlot u).base ∧
    (addEntry c s).regs.get .rsp = (stack u).body - 8#64 ∧
    (addEntry c s).mem.readSize .q ((addEntry c s).regs.get .rsp) = CellRoutine.link 5 (call c.adx .add) c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  simp (config := {decide := true}) [addEntry,launch,Calls.entered,Regs.get_set_ne,a,b,d,
    keep.1,h.term.bank.sp,Crypto.X86_64.read64_write64]

open Crypto.HMACSHA256 (regionSlice_valid)
theorem Summand.linkFrame (q : Address)
    (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (addEntry c s).mem).cells q = (byteView (total s).mem).cells q := by
  have link : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid h.term.bank.room.space.room)
      (by change 3688 + 8 ≤ 3944;decide)
  have mem : (addEntry c s).mem = (total s).mem.writeSize .q
      (stack u).child (CellRoutine.link 5 (call c.adx .add) c.base) := by
    change _ = (total s).mem.writeSize .q ((stack u).body - 8#64) _
    rw [← h.fields.2.2.2.1]
    unfold addEntry launch
    rfl
  rw [mem,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ link q away

#print axioms Summand.linkFrame

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

theorem Summand.space :
    (Sum.sumSlot u).Valid ∧ Crypto.BlsMillerLoop.Within (Sum.sumSlot u) (stack u).full ∧
    (Sum.sumSlot u).Disjoint (l.scratch v) := by
  have space := h.term.bank.room.space
  have valid := Stack.local_valid space.room
  have fit : 128 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have inside : Crypto.BlsMillerLoop.Within (Sum.sumSlot u) (stack u).full :=
    fun q hit => Stack.local_in space.room q (regionSlice_inside _ _ _ valid fit q hit)
  exact ⟨regionSlice_valid _ _ _ valid fit,inside,fun q hit => space.scratch q ⟨inside q hit.1,hit.2⟩⟩

theorem Summand.altered (q : Address) (link : ¬(stack u).returnSlot.Contains q)
    (away : ¬(regionSlice (stack u).localFrame 120 8).Contains q) :
    (byteView (addEntry c s).mem).cells q = (byteView s.mem).cells q := by
  rw [h.linkFrame q link,h.ready.2.1,Crypto.X86_64.byteView_write64]
  have valid := Stack.local_valid h.term.bank.room.space.room
  exact Crypto.BlsPairingCheck.outside_store _ _
    (regionSlice_valid _ _ _ valid (by change 120 + 8 ≤ 248; decide)) q away

attribute [local irreducible] addEntry

theorem Summand.scratch : Unchanged (byteView s.mem) (byteView (addEntry c s).mem) (l.scratch v) := by
  have space := h.term.bank.room.space
  have valid := Stack.local_valid space.room
  intro q hit
  exact h.altered q (fun bad => space.scratch q ⟨Stack.link_in space.room q bad,hit⟩)
    (fun bad => space.scratch q ⟨Stack.local_in space.room q
      (regionSlice_inside _ _ _ valid (by change 120 + 8 ≤ 248; decide) q bad),hit⟩)

theorem Summand.input :
    Accumulator.Work l v y es i j sum coeff (byteView (addEntry c s).mem) :=
  h.term.data.keep h.term.bank.room h.scratch

theorem Summand.value :
    BatchInverse.residue (byteView (addEntry c s).mem) (temp l v u).base =
      FrInverse.encodeValue ((coeff[j]'(h.term.lt.trans_eq h.input.row.len.symm)) * h.input.row.power) := by
  have room := h.term.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : 160 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 248;decide
  have same : Unchanged (byteView s.mem) (byteView (addEntry c s).mem) (temp l v u) :=
    fun q hit => h.altered q (fun bad => Stack.link_local room q
      ⟨bad,regionSlice_inside _ _ _ valid fit q hit⟩)
      (fun bad => regionSlices_disjoint _ 120 8 160 32 valid (by decide) fit q ⟨bad,hit⟩)
  exact (BatchInverse.scalar_same (regionSlice_valid _ _ _ valid fit) rfl same).trans h.term.value

#print axioms Summand.fields
#print axioms Summand.space
#print axioms Summand.altered
#print axioms Summand.scratch
#print axioms Summand.input
#print axioms Summand.value
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
