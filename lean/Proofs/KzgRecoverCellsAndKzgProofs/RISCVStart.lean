import Proofs.KzgRecoverCellsAndKzgProofs.RISCVEnter
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCountStage

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)
open Crypto.Poly1305.RISCV64 (reservedStack)
variable {l : Layout} {v : Input} {s t : CPU}

def started (s : CPU) := execute (startCode .recover) s
def guarded (s : CPU) := execute (ops false) (started s)
def front (s : CPU) := observations (startCode .recover) s ++ observations (ops false) (started s)

theorem Entry.start (h : Entry l v s) :
    (started s).pc = s.pc + 40#64 ∧
    (started s).reg 2 = (stack s).body ∧ (started s).mem = stackMemory s ∧
    (started s).reg 20 = l.work ∧ (capacity (started s) false).toNat = v.capacity := by
  obtain ⟨p,z,m,_,args⟩ := start_effect .recover s
  simp only [arguments] at args
  have w : (started s).reg 20 = s.reg 13 := args.2.2.1
  refine ⟨p,z,m,w.trans h.work,?_⟩
  · change ((started s).mem.read64 ((started s).reg 20)).toNat = _
    rw [w]
    unfold started
    rw [m]
    exact h.cap

theorem Entry.branch (h : Entry l v s) :
    (guarded s).pc = s.pc + (if v.capacity < required 0 then 1134#64 else 58#64) ∧
    (guarded s).mem = stackMemory s := by
  obtain ⟨p,_,m,_,cap⟩ := h.start
  have fit : BatchImages.BlobCount (count (started s) false) := by simp [BatchImages.BlobCount,count]
  obtain ⟨pos,mem⟩ := guard_effect (started s) false fit
  refine ⟨?_,mem.trans m⟩
  unfold guarded
  rw [pos,cap,p,BitVec.add_assoc]
  change s.pc + (_ + (if v.capacity < required 0 then 1094#64 else 18#64)) = _
  split <;> rfl

#print axioms Entry.start
#print axioms Entry.branch
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
