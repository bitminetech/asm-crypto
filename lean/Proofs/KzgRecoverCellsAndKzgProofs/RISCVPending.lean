import Proofs.KzgRecoverCellsAndKzgProofs.RISCVAdvance

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)

variable {l : Layout} {v : Input} {s t : CPU}

def pending (s : CPU) := beginChecks (guarded s)

def workArgs (l : Layout) (s : CPU) : Registers :=
  {initial l s with work := l.work + 8}


theorem Entry.checked (h : Entry l v s) (enough : required 0 ≤ v.capacity) :
    (pending s).pc = s.pc + 64#64 ∧
    bank (pending s) = workArgs l s ∧ ((pending s).reg 23).toNat = v.indices.length ∧
    (pending s).mem = stackMemory s := by
  have idx : (guarded s).reg 18 = l.indices.area.base := congrArg Registers.indices h.guardedArgs
  obtain ⟨pos,memory⟩ := h.branch
  rw [if_neg (Nat.not_lt.mpr enough)] at pos
  obtain ⟨p,b,d,m⟩ := advance (guarded s)
  unfold pending
  rw [p,pos,BitVec.add_assoc,b,h.guardedArgs,d]
  refine ⟨rfl,rfl,?_,m.trans memory⟩
  · rw [loadCount,idx,memory]
    exact h.contents.counts.1

#print axioms Entry.checked
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
