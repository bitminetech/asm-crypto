import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleFactor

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
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrMul.X86_64 (leftRegion rightRegion resultRegion)
variable (h : Factor c l v p y es u i s)
include h
attribute [local irreducible] mulArgs

theorem Factor.fields :
    (mulEntry c s).regs.get .rdi = (Powers.cell l v i).base ∧
    (mulEntry c s).regs.get .rsi = (Accumulator.temporary l v).base ∧
    (mulEntry c s).regs.get .rdx = (Scaling.cell l v i).base ∧
    (mulEntry c s).regs.get .rsp = (stack u).body - 8#64 ∧
    (mulEntry c s).mem.readSize .q ((mulEntry c s).regs.get .rsp) = CellRoutine.link 5 (call c.adx .mul) c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  simp (config := {decide := true}) [mulEntry,launch,Calls.entered,Regs.get_set_ne,a,b,d,
    keep.1,h.tick.bank.sp,Crypto.X86_64.read64_write64]

open Crypto.HMACSHA256 (regionSlice_valid)
theorem Factor.linkFrame (q : Address)
    (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (mulEntry c s).mem).cells q = (byteView (mulArgs s).mem).cells q := by
  have link : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid h.tick.bank.room.space.room)
      (by change 3688 + 8 ≤ 3944;decide)
  have mem : (mulEntry c s).mem = (mulArgs s).mem.writeSize .q
      (stack u).child (CellRoutine.link 5 (call c.adx .mul) c.base) := by
    change _ = (mulArgs s).mem.writeSize .q ((stack u).body - 8#64) _
    rw [← h.fields.2.2.2.1]
    unfold mulEntry launch
    rfl
  rw [mem,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ link q away

#print axioms Factor.linkFrame

theorem Factor.altered :
    ∀ q : Address, ¬(stack u).returnSlot.Contains q →
      (byteView (mulEntry c s).mem).cells q = (byteView s.mem).cells q := by
  intro q miss
  rw [h.linkFrame q miss,h.ready.2.1]

attribute [local irreducible] mulEntry

theorem Factor.inputs :
    Unchanged (byteView s.mem) (byteView (mulEntry c s).mem) (l.scratch v) := by
  intro q hit
  exact h.altered q (fun bad => h.tick.bank.room.space.scratch q
    ⟨Stack.link_in h.tick.bank.room.space.room q bad,hit⟩)

theorem Factor.regions :
    leftRegion (mulEntry c s) = Powers.cell l v i ∧
    rightRegion (mulEntry c s) = Accumulator.temporary l v ∧
    resultRegion (mulEntry c s) = Scaling.cell l v i := by
  obtain ⟨a,b,d,_⟩ := h.fields
  exact ⟨congrArg (fun q => (⟨q,32⟩ : Region)) a,congrArg (fun q => (⟨q,32⟩ : Region)) b,
    congrArg (fun q => (⟨q,32⟩ : Region)) d⟩

#print axioms Factor.fields
#print axioms Factor.altered
#print axioms Factor.inputs
#print axioms Factor.regions
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
