import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateWriteback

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


def placed (s : State) := copied s

theorem AddSite.copy_regs (grant : CopyAccess (added c s)) :
    Arrays.Keep (added c s) (placed (added c s)) ∧
    (placed (added c s)).pc = c.base + 1240#64 ∧
    (placed (added c s)).readReg64 .x27 = BitVec.ofNat 64 i ∧
    (placed (added c s)).readReg64 .x28 = (Accumulator.area l v).base ∧
    (placed (added c s)).readReg64 .x13 = BitVec.ofNat 64 j := by
  obtain ⟨k,pc,idx,buf,num,_⟩ := copy_effect (added c s) grant
  refine ⟨k,?_,idx.trans h.saved.2.1,buf.trans h.saved.2.2,num.trans h.number⟩
  rw [placed,pc,h.returned.1,BitVec.add_assoc];rfl

theorem AddSite.memory (grant : CopyAccess (added c s)) :
    (placed (added c s)).mem = Totals.copied (added c s).mem
      (Sum.sumSlot u).base (Accumulator.cell l v j).base := by
  have mem := (copy_effect (added c s) grant).2.2.2.2.2
  rw [placed,mem,h.returned.2,h.dest]
  rfl

theorem AddSite.advanced (grant : CopyAccess (added c s)) :
    Accumulator.Work l v y es i (j+1) sum coeff (placed (added c s)).mem :=
  h.data.advance h.bank.room h.visit.term.lt (Sum.sumSlot u) h.value (h.memory grant)

theorem AddSite.keeps_stack (grant : CopyAccess (added c s)) :
    Unchanged (added c s).mem (placed (added c s)).mem (stack u).full := by
  rw [h.memory grant]
  have stored := Totals.copy_result (added c s).mem (Sum.sumSlot u)
    (Accumulator.cell l v j) h.destInfo.1 rfl
  have r := h.bank.room
  intro q hit
  exact stored.frame q (fun bad => r.space.scratch q
    ⟨hit,(Accumulator.usable r).inside q ((Accumulator.location r h.visit.term.lt).2 q bad)⟩)

theorem AddSite.afterBank (grant : CopyAccess (added c s)) : Clear.Bank l v p u (placed (added c s)) := by
  apply h.bank.move (h.copy_regs grant).1
  have r := h.bank.room
  have localEq : Unchanged (added c s).mem (placed (added c s)).mem (stack u).localFrame :=
    fun q hit => h.keeps_stack grant q (Stack.local_in r.space.room q hit)
  exact fun d small => r.localWord localEq d (by omega)

#print axioms AddSite.copy_regs
#print axioms AddSite.memory
#print axioms AddSite.advanced
#print axioms AddSite.keeps_stack
#print axioms AddSite.afterBank
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
