import Proofs.KzgRecoverCellsAndKzgProofs.RISCVChain

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Gate (first trace rangeLog runChecks)
open Range (low high)
variable {c : Context} {v : Input} {s t : CPU} {ptr : Address}

structure Counts (c : Context) (s : CPU) : Prop where
  length : Allowed c .length s
  lowTest : (first s).pc = s.pc + 8#64 → Allowed c .low (first s)
  highTest : (first s).pc = s.pc + 8#64 →
    (execute low (first s)).pc = (first s).pc + 8#64 →
    Allowed c .high (execute low (first s))

theorem Counts.path (h : Counts c s) (entry : Gate.Entry v c.base ptr s) (installed : Installed c s) :
    Path c s (trace s) (runChecks s) := by
  have init := step .length entry.start installed h.length
  unfold trace runChecks
  split
  · rename_i good
    have pc : (first s).pc = c.base + BitVec.ofNat 64 (offset .low) := by
      rw [good,entry.start,BitVec.add_assoc]
      rfl
    have check := step .low pc (keep init installed) (h.lowTest good)
    dsimp only [rangeLog,Range.run]
    split
    · rename_i next
      have dest : (execute low (first s)).pc = c.base + BitVec.ofNat 64 (offset .high) := by
        rw [next,pc,BitVec.add_assoc]
        rfl
      have endTest := step .high dest (keep check (keep init installed)) (h.highTest good next)
      exact init.append (check.append endTest)
    · exact init.append check
  · exact init

#print axioms Counts.path
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
