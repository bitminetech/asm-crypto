import Proofs.KzgVerifyCellKzgProofBatch.ARMSumCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located launch result

def placed (c : Context) (s : State) := copied (result c s)

theorem Site.copy_regs (h : Site c l v p y u i s) (grants : CopyAccess (result c s)) :
    Arrays.Keep (result c s) (placed c s) ∧
    (placed c s).pc = c.base + 928#64 ∧
    (placed c s).readReg64 .x27 = BitVec.ofNat 64 i := by
  obtain ⟨k,pc,idx,_⟩ := copy_effect (result c s) grants
  refine ⟨k,?_,idx.trans h.saved.2.1⟩
  rw [placed,pc,h.returned.1,BitVec.add_assoc];rfl

theorem Site.copied_memory (h : Site c l v p y u i s) (grants : CopyAccess (result c s)) :
    (placed c s).mem = Totals.copied (result c s).mem (sumSlot u).base (Totals.cell l v h.visit.index).base := by
  have mem := (copy_effect (result c s) grants).2.2.2
  rw [placed,mem,h.returned.2,h.saved.2.2]
  rfl

theorem Site.stored (h : Site c l v p y u i s) (grants : CopyAccess (result c s)) :
    BatchInverse.Stored (Totals.cell l v h.visit.index) (result c s).mem (placed c s).mem
      (BatchInverse.residue (result c s).mem (sumSlot u).base) := by
  rw [h.copied_memory grants]
  exact Totals.copy_result _ _ _ (h.visit.operands.dest h.visit.fetch.bank.room h.visit.space.2.2).1 rfl

theorem Site.advanced (h : Site c l v p y u i s) (grants : CopyAccess (result c s)) :
    Totals.Stored l v p y (i+1) (placed c s).mem := by
  have col := Columns.usable h.bank.room.space.valid h.bank.room.ready 6 (by decide)
  have store := h.stored grants
  exact h.update store.result (fun q hit away =>
    (store.frame q away).trans (h.scratch q (col.inside q hit)))

theorem Site.away (h : Site c l v p y u i s) (grants : CopyAccess (result c s))
    (q : Address) (free : ¬(stack u).full.Contains q) (other : ¬(Totals.area l v).Contains q) :
    (placed c s).mem.cells q = s.mem.cells q := by
  have loc := Totals.location h.bank.room (h.visit.bound.trans_le h.visit.fetch.totals.batch.short)
  exact ((h.stored grants).frame q (fun bad => other (loc.2 q bad))).trans (h.outside q free)

theorem Site.source (h : Site c l v p y u i s) (grants : CopyAccess (result c s)) :
    Totals.Source l v p y (placed c s).mem :=
  h.visit.fetch.source.keep h.bank.room h.visit.fetch.totals.batch (h.away grants)

#print axioms Site.copy_regs
#print axioms Site.copied_memory
#print axioms Site.stored
#print axioms Site.advanced
#print axioms Site.away
#print axioms Site.source
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
