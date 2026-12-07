import Proofs.P256PointAdd.ARMInvoke

namespace Crypto.P256.PointAdd.ARM64

open Arm64 (State)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Cryptography.Secp256r1 (Montgomery)

def codeRegions (base : BitVec 64) : List Region :=
  [⟨base, 1152⟩, ⟨base + 0x9b0#64, 872⟩, ⟨base + 0xd20#64, 92⟩, ⟨base + 0xd80#64, 88⟩]

/-- Executable bytes are shared. Scratch and result bytes have exclusive
    ownership. Input bytes may also be in the result when adding in place. -/
def borrowScope (base : BitVec 64) (s : State) : BorrowScope where
  shared p :=
    (inputBuffer s).Contains p ∨ (secondBuffer s).Contains p ∨ (literals base).Contains p ∨
    ∃ region ∈ codeRegions base, region.Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

theorem execute_borrowed {base : BitVec 64} (s : State) (c : Invocation base s)
    (scope : ScopedPermissions (borrowScope base s) s.mem)
    (first second : Point Montgomery) (input : readPoint s (inputBuffer s).base = residues first)
    (secondInput : readPoint s (secondBuffer s).base = residues second) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧ Result s t first second ∧
      ∀ e ∈ events, CallAccess (borrowScope base s) (observedAccessEvent e) := by
  obtain ⟨t, events, run, result, _, _⟩ := execute_invocation s c first second input secondInput
  exact ⟨t, events, run, result, run.borrowed_accesses scope⟩

theorem execute_scheduled {base : BitVec 64} (s : State) (c : Invocation base s)
    (scope : ScopedPermissions (borrowScope base s) s.mem)
    (first second : Point Montgomery) (input : readPoint s (inputBuffer s).base = residues first)
    (secondInput : readPoint s (secondBuffer s).base = residues second)
    (env : BorrowEnvironment (borrowScope base s) (fun _ => True)) (tick : Nat) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn (borrowScope base s).protected s.mem actual.mem) :
    ∃ t working events, LinkedExecution (imageAt base) s events t ∧ Result s t first second ∧
      LinkedSchedule (imageAt base) env tick actual events working ∧
      CPUProjection t = CPUProjection working ∧
      SameCellsOn (borrowScope base s).protected t.mem working.mem := by
  obtain ⟨t, events, run, result, _, _⟩ := execute_invocation s c first second input secondInput
  obtain ⟨working, scheduled, out, agrees⟩ := run.scheduled env scope tick actual cpu cells
  exact ⟨t, working, events, run, result, scheduled, out, agrees⟩

end Crypto.P256.PointAdd.ARM64
