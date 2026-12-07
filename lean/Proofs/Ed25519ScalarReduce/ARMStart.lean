import Proofs.Ed25519ScalarReduce.ARMChildCalls
import Proofs.Ed25519ScalarReduce.ARMArguments
import Proofs.Ed25519ScalarReduce.ARMConstants
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (decoded_keepsReadable decoded_keepsWritable linkedBranch linkedBranch_effect)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.ModMul.ARM64 (inverse)

theorem Invocation.snapshot_state {base : Addr} (call : Invocation base) :
    let done := afterSnapshots call.cpu
    done.readReg64 .x19 = call.cpu.readReg64 .x1 ∧
      done.readReg64 .x20 = (poolRegion base).base ∧
      done.sp = (localsRegion call.cpu).base ∧ done.pc = base + 92 ∧ done.status = .Running := by
  obtain ⟨_, output, modulus, _, stack, pc, _, live⟩ := call.before_copy_pointer
  have low := copyBlock_effect (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide))
  have high := copyBlock_effect (afterLow call.cpu) 32 call.second_snapshot_grants
  refine ⟨high.output.trans (low.output.trans output), high.modulus.trans (low.modulus.trans modulus),
    high.sp.trans (low.sp.trans stack), ?_, high.status.trans (low.status.trans live)⟩
  have lowPC : (afterLow call.cpu).pc = (beforeCopy call.cpu).pc + 24 := low.pc
  have highPC : (afterSnapshots call.cpu).pc = (afterLow call.cpu).pc + 24 := high.pc
  rw [highPC, lowPC, pc]
  bv_omega

theorem Invocation.snapshots_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p) :
    (afterSnapshots call.cpu).mem.cells p = call.cpu.mem.cells p := by
  have beyond (off : Nat) (fits : off + 32 ≤ 224) :
      32 ≤ (p - (regionSlice (localsRegion call.cpu) off 32).base).toNat := by
    have valid := Crypto.HMACSHA256.regionSlice_valid (localsRegion call.cpu) off 32 call.stack.valid fits
    exact caller_outside_delta _ valid p (fun h => outside (slot_inside call off 32 fits p h))
  have low : 32 ≤ (p - copyTarget (beforeCopy call.cpu) 0).toNat := by
    rw [call.low_copy_cursors.2]
    exact beyond 0 (by decide)
  have high : 32 ≤ (p - copyTarget (afterLow call.cpu) 32).toNat := by
    rw [call.high_copy_cursors.2]
    exact beyond 32 (by decide)
  exact (copied_outside (afterLow call.cpu) 32 call.second_snapshot_grants p high).trans
    ((copied_outside (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide)) p low).trans
      (call.before_copy_shared p outside))

def beforeFirstMultiply (s : Arm64.State) := runDecoded mulLowerArgs (afterSnapshots s)

theorem first_prefix (s : Arm64.State) : runDecoded (setup ++ mulLowerArgs) s = beforeFirstMultiply s := by
  rw [run_append, setup_effect]
  rfl

theorem Invocation.first_arguments {base : Addr} (call : Invocation base) :
    let before := beforeFirstMultiply call.cpu
    let stack := (localsRegion call.cpu).base
    let pool := (poolRegion base).base
    before.readReg64 .x0 = stack ∧ before.readReg64 .x1 = pool + 72 ∧
      before.readReg64 .x2 = pool ∧ before.readReg64 .x3 = stack + 64 ∧
      before.readReg64 .x19 = call.cpu.readReg64 .x1 ∧
      before.readReg64 .x20 = pool ∧ before.sp = stack ∧ before.pc = base + 108 ∧
      before.mem = (afterSnapshots call.cpu).mem ∧ before.status = .Running := by
  obtain ⟨output, pool, sp, pc, live⟩ := call.snapshot_state
  have args := mulLower_arguments (afterSnapshots call.cpu)
  refine ⟨args.first.trans sp, ?_, args.third.trans pool, ?_, args.resultPointer.trans output,
    args.modulusPointer.trans pool, args.stack.trans sp, ?_, args.memory, args.status.trans live⟩
  · exact args.second.trans (congrArg (· + 72) pool)
  · exact args.fourth.trans (congrArg (· + 64) sp)
  · exact (args.pc.trans (congrArg (· + 16) pc)).trans (by bv_omega)

theorem Invocation.first_prefix_replays {base : Addr} (call : Invocation base) :
    ∃ events, LinkedRun base call.cpu events (beforeFirstMultiply call.cpu) := by
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.entry
  have awake : (runDecoded (setup ++ mulLowerArgs) call.cpu).status = .Running := by
    rw [first_prefix]
    exact call.first_arguments.2.2.2.2.2.2.2.2.2
  simpa only [first_prefix] using replay_entry_fragment (base := base) sites.1 entry (call.code .entry) awake

theorem Invocation.first_can_read {base : Addr} (call : Invocation base) (p : Addr) (bytes : Nat)
    (read : call.cpu.mem.canRead p bytes = true) :
    (beforeFirstMultiply call.cpu).mem.canRead p bytes = true := by
  rw [← first_prefix]
  exact decoded_keepsReadable _ _ p bytes (by decide +kernel) read

theorem Invocation.first_can_write {base : Addr} (call : Invocation base) (p : Addr) (bytes : Nat)
    (write : call.cpu.mem.canWrite p bytes = true) :
    (beforeFirstMultiply call.cpu).mem.canWrite p bytes = true := by
  rw [← first_prefix]
  exact decoded_keepsWritable _ _ p bytes (by decide +kernel) write

end Crypto.Ed25519.ScalarReduce.ARM64
