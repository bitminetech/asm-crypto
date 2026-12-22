import Proofs.P256PointAdd.ARMInvoke

namespace Crypto.P256.PointAdd.ARM64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Arm64 (State)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

/-- Derive the complete executable footprint from the very same programs used
    by the linked execution and code-loading obligations. -/
def codeRegion (base : BitVec 64) (routine : Routine) : Region :=
  let program := imageAt base routine
  ⟨program.base, program.code.length⟩

def borrowScope (base : BitVec 64) (s : State) : BorrowScope where
  shared p :=
    (inputBuffer s).Contains p ∨ (secondBuffer s).Contains p ∨ (literals base).Contains p ∨
    ∃ routine, (codeRegion base routine).Contains p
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
