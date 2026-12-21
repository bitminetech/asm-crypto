import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args located launch result

def placed (c : Context) (s : CPU) := copied (result c s)

theorem Site.copy_regs (h : Site c l v p y u i s) :
    Arrays.Keep (result c s) (placed c s) ∧
    (placed c s).pc = c.base + 724#64 ∧
    (placed c s).reg 25 = BitVec.ofNat 64 i := by
  obtain ⟨k,pc,idx,_⟩ := copy_effect (result c s)
  refine ⟨k,?_,idx.trans h.saved.2.1⟩
  rw [placed,pc,h.returned.1,BitVec.add_assoc];rfl

theorem Site.copied_memory (h : Site c l v p y u i s) :
    (placed c s).mem = Totals.copied (result c s).mem (sumSlot u).base (Totals.cell l v h.visit.index).base := by
  obtain ⟨ok,_,sep⟩ := h.visit.operands.dest h.visit.fetch.bank.room h.visit.space.2.2
  have mem := (copy_effect (result c s)).2.2.2
  rw [placed,mem,h.returned.2,h.saved.2.2]
  exact Crypto.BlsG1Neg.copied_words_memory 4 _ _ _ h.visit.space.1 ok sep

theorem Site.stored (h : Site c l v p y u i s) :
    BatchInverse.Stored (Totals.cell l v h.visit.index) (result c s).mem (placed c s).mem
      (BatchInverse.residue (result c s).mem (sumSlot u).base) := by
  rw [h.copied_memory]
  exact Totals.copy_result _ _ _ (h.visit.operands.dest h.visit.fetch.bank.room h.visit.space.2.2).1 rfl

theorem Site.advanced (h : Site c l v p y u i s) :
    Totals.Stored l v p y (i+1) (placed c s).mem := by
  have col := Columns.usable h.bank.room.space.valid h.bank.room.ready 6 (by decide)
  have store := h.stored
  exact h.update store.result (fun q hit away =>
    (store.frame q away).trans (h.scratch q (col.inside q hit)))

theorem Site.away (h : Site c l v p y u i s)
    (q : Address) (free : ¬(stack u).full.Contains q) (other : ¬(Totals.area l v).Contains q) :
    (placed c s).mem.cells q = s.mem.cells q := by
  have loc := Totals.location h.bank.room (h.visit.bound.trans_le h.visit.fetch.totals.batch.short)
  exact ((h.stored).frame q (fun bad => other (loc.2 q bad))).trans (h.outside q free)

theorem Site.source (h : Site c l v p y u i s) :
    Totals.Source l v p y (placed c s).mem :=
  h.visit.fetch.source.keep h.bank.room h.visit.fetch.totals.batch (h.away)

#print axioms Site.copy_regs
#print axioms Site.copied_memory
#print axioms Site.stored
#print axioms Site.advanced
#print axioms Site.away
#print axioms Site.source
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
