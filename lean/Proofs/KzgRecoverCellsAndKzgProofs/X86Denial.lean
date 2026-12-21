import Proofs.KzgRecoverCellsAndKzgProofs.X86Gateway

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Gate (first trace runChecks errorOps)
open Crypto.Kzg.BatchImages.X86_64 (leave)
variable {c : Context} {v : Input} {s t : Cpu} {ptr : Address} {r : Route}

def reportPart : Route → Part
  | .mismatch => .mismatch
  | .few => .few
  | .many => .many
  | .proceed => .zero

def leavePart : Route → Part
  | .mismatch => .mismatchLeave
  | .few => .fewLeave
  | .many => .restore
  | .proceed => .restore

def marked (r : Route) (s : Cpu) := execute (errorOps r) s
def denied (r : Route) (s : Cpu) := execute (leave .recover) (marked r s)
def exitLog (r : Route) (s : Cpu) :=
  rangeEvents (errorOps r) s ++ rangeEvents (leave .recover) (marked r s)

structure Denial (c : Context) (r : Route) (s : Cpu) : Prop where
  report : Allowed c (reportPart r) s
  restore : Allowed c (leavePart r) (marked r s)

theorem Denial.path (d : Denial c r s) (bad : r ≠ .proceed) (image : Installed c s)
    (pos : s.rip = c.base + Gate.offset r)
    (dest : (marked r s).rip = c.base + Gate.leaveAt r) :
    Path c s (exitLog r s) (denied r s) := by
  have pc : s.rip = c.base + BitVec.ofNat 64 (offset (reportPart r)) := by
    cases r <;> first | exact pos | exact absurd rfl bad
  have landing : (marked r s).rip = c.base + BitVec.ofNat 64 (offset (leavePart r)) := by
    cases r <;> first | exact dest | exact absurd rfl bad
  have status := step (reportPart r) pc image d.report
  have codeEq : code (reportPart r) = errorOps r := by
    cases r <;> first | rfl | exact absurd rfl bad
  rw [codeEq] at status
  have last := step (leavePart r) landing (keep status image) d.restore
  rw [show code (leavePart r) = leave .recover by cases r <;> rfl] at last
  exact status.append last

theorem Counts.rejected (h : Counts c s) (entry : Gate.Entry v c.base ptr s) (image : Installed c s)
    (bad : route v ≠ .proceed) (d : Denial c (route v) (runChecks s))
    (dest : (marked (route v) (runChecks s)).rip = c.base + Gate.leaveAt (route v)) :
    Path c s (trace s ++ exitLog (route v) (runChecks s)) (denied (route v) (runChecks s)) := by
  have p := h.path entry image
  exact p.append (d.path bad (keep p image) (Gate.result entry).1 dest)

#print axioms Denial.path
#print axioms Counts.rejected
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
