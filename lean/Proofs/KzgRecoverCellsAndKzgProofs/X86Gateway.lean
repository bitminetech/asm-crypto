import Proofs.KzgRecoverCellsAndKzgProofs.X86Chain

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Gate (first trace rangeLog runChecks)
open Range (low high)
variable {c : Context} {v : Input} {s t : Cpu} {ptr : Address}

structure Counts (c : Context) (s : Cpu) : Prop where
  length : Allowed c .length s
  lowTest : (first s).rip = s.rip + 11#64 → Allowed c .low (first s)
  highTest : (first s).rip = s.rip + 11#64 →
    (execute low (first s)).rip = (first s).rip + 10#64 →
    Allowed c .high (execute low (first s))

theorem Counts.path (h : Counts c s) (entry : Gate.Entry v c.base ptr s) (installed : Installed c s) :
    Path c s (trace s) (runChecks s) := by
  have init := step .length entry.start installed h.length
  unfold trace runChecks
  split
  · rename_i good
    have pc : (first s).rip = c.base + BitVec.ofNat 64 (offset .low) := by
      rw [good,entry.start,BitVec.add_assoc]
      rfl
    have check := step .low pc (keep init installed) (h.lowTest good)
    dsimp only [rangeLog,Range.run]
    split
    · rename_i next
      have dest : (execute low (first s)).rip = c.base + BitVec.ofNat 64 (offset .high) := by
        rw [next,pc,BitVec.add_assoc]
        rfl
      have endTest := step .high dest (keep check (keep init installed)) (h.highTest good next)
      exact init.append (check.append endTest)
    · exact init.append check
  · exact init

#print axioms Counts.path
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
