import Proofs.KzgVerifyCellKzgProofBatch.X86SumRestore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

def placed (c : Context) (s : Cpu) := copied c s

theorem Site.copy_regs (h : Site c l v p y u i s) :
    Arrays.Keep (result c s) (placed c s) ∧
    (placed c s).rip = c.base + 1112#64 := by
  obtain ⟨keep,_,pc,_⟩ := h.restored
  obtain ⟨k,after⟩ := VectorCopy.registers (Sum.restored c s)
  refine ⟨keep.trans k,?_⟩
  rw [placed,copied,after,pc,BitVec.add_assoc];rfl

theorem Site.copied_memory (h : Site c l v p y u i s) :
    (byteView (placed c s).mem) = Totals.copied (byteView (result c s).mem) (sumSlot u).base (Totals.cell l v h.visit.index).base := by
  obtain ⟨ok,_,sep⟩ := h.visit.operands.dest h.visit.fetch.bank.room h.visit.space.2.2
  obtain ⟨_,mem,_,dest,sp,_⟩ := h.restored
  rw [placed,copied]
  have src : (Sum.restored c s).regs.get .rsp + 128#64 = (sumSlot u).base := by rw [sp];rfl
  have valid : (Crypto.BlsG1Neg.copyRegion ((Sum.restored c s).regs.get .rsp + 128#64) 4).Valid := by
    rw [src]; exact h.visit.space.1
  rw [VectorCopy.memory _ valid (by rw [dest];exact ok) (by rw [src,dest];exact sep),dest,src,mem]

theorem Site.stored (h : Site c l v p y u i s) :
    BatchInverse.Stored (Totals.cell l v h.visit.index) (byteView (result c s).mem) (byteView (placed c s).mem)
      (BatchInverse.residue (byteView (result c s).mem) (sumSlot u).base) := by
  rw [h.copied_memory]
  exact Totals.copy_result _ _ _ (h.visit.operands.dest h.visit.fetch.bank.room h.visit.space.2.2).1 rfl

theorem Site.advanced (h : Site c l v p y u i s) :
    Totals.Stored l v p y (i+1) (byteView (placed c s).mem) := by
  have col := Columns.usable h.bank.room.space.valid h.bank.room.ready 6 (by decide)
  have store := h.stored
  exact h.update store.result (fun q hit away =>
    (store.frame q away).trans (h.scratch q (col.inside q hit)))

theorem Site.away (h : Site c l v p y u i s)
    (q : Address) (free : ¬(stack u).full.Contains q) (other : ¬(Totals.area l v).Contains q) :
    (byteView (placed c s).mem).cells q = (byteView s.mem).cells q := by
  have loc := Totals.location h.bank.room (h.visit.bound.trans_le h.visit.fetch.totals.batch.short)
  exact ((h.stored).frame q (fun bad => other (loc.2 q bad))).trans (h.outside q free)

theorem Site.source (h : Site c l v p y u i s) :
    Totals.Source l v p y (byteView (placed c s).mem) :=
  h.visit.fetch.source.keep h.bank.room h.visit.fetch.totals.batch (h.away)

#print axioms Site.copy_regs
#print axioms Site.copied_memory
#print axioms Site.stored
#print axioms Site.advanced
#print axioms Site.away
#print axioms Site.source
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
