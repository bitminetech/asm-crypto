import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateWriteback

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


theorem AddSite.copy_regs :
    Arrays.Keep (added c s) (placed (added c s)) ∧
    (placed (added c s)).rip = c.base + 1510#64 := by
  obtain ⟨keep,_,pc,_⟩ := restore_effect _ h.effect.1.live
  obtain ⟨k,after⟩ := Sum.VectorCopy.registers (restored (added c s))
  refine ⟨keep.trans k,?_⟩
  rw [placed,after,pc,h.returned.1,BitVec.add_assoc,BitVec.add_assoc];rfl

theorem AddSite.memory :
    (byteView (placed (added c s)).mem) = Totals.copied (byteView (added c s).mem)
      (Sum.sumSlot u).base (Accumulator.cell l v j).base := by
  obtain ⟨ok,sep⟩ := h.destInfo
  obtain ⟨keep,mem,_,_⟩ := restore_effect _ h.effect.1.live
  have src : (restored (added c s)).regs.get .rsp + 128#64 = (Sum.sumSlot u).base := by
    rw [keep.1,h.returned.2];rfl
  have valid : (Crypto.BlsG1Neg.copyRegion ((restored (added c s)).regs.get .rsp + 128#64) 4).Valid := by
    rw [src]; exact h.visit.space.1
  rw [placed,Sum.VectorCopy.memory _ valid (by rw [h.dest];exact ok) (by rw [src,h.dest];exact sep),
    h.dest,src,mem]

theorem AddSite.advanced :
    Accumulator.Work l v y es i (j+1) sum coeff (byteView (placed (added c s)).mem) :=
  h.data.advance h.bank.room h.visit.term.lt (Sum.sumSlot u) h.value (h.memory)

theorem AddSite.keeps_stack :
    Unchanged (byteView (added c s).mem) (byteView (placed (added c s)).mem) (stack u).full := by
  rw [h.memory]
  have stored := Totals.copy_result (byteView (added c s).mem) (Sum.sumSlot u)
    (Accumulator.cell l v j) h.destInfo.1 rfl
  have r := h.bank.room
  intro q hit
  exact stored.frame q (fun bad => r.space.scratch q
    ⟨hit,(Accumulator.usable r).inside q ((Accumulator.location r h.visit.term.lt).2 q bad)⟩)

theorem AddSite.afterBank : Clear.Bank l v p u (placed (added c s)) := by
  apply h.bank.move (h.copy_regs).1
  have r := h.bank.room
  have localEq : Unchanged (byteView (added c s).mem) (byteView (placed (added c s)).mem) (stack u).localFrame :=
    fun q hit => h.keeps_stack q (Stack.local_in r.space.room q hit)
  exact fun d small => r.localWord localEq d (by omega)

#print axioms AddSite.copy_regs
#print axioms AddSite.memory
#print axioms AddSite.advanced
#print axioms AddSite.keeps_stack
#print axioms AddSite.afterBank
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
