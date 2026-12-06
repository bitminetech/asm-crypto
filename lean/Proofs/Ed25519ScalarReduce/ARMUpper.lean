import Proofs.Ed25519ScalarReduce.ARMResources

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (radix referenceBytes)
open EthLib.Base.ByteOrder (toLE)

def beforeUpperMultiply (s : Arm64.State) := runDecoded mulUpperArgs (afterFirstMultiply s)
abbrev upperDisplacement : Addr := mulDelta - 128
def upperMultiply (s : Arm64.State) := linkedBranch (beforeUpperMultiply s) upperDisplacement
def afterUpperMultiply (s : Arm64.State) := ScalarMul.ARM64.execute (upperMultiply s)

structure MultiplyCursor (s : Arm64.State) (lhs rhs pool output : Addr) : Prop where
  lhsArg : s.readReg64 .x0 = lhs
  rhsArg : s.readReg64 .x1 = rhs
  modulusArg : s.readReg64 .x2 = pool
  outputArg : s.readReg64 .x3 = output

theorem MultiplyCursor.branch {s : Arm64.State} {lhs rhs modulus output : Addr}
    (args : MultiplyCursor s lhs rhs modulus output) (delta : Addr) :
    MultiplyCursor (linkedBranch s delta) lhs rhs modulus output :=
  ⟨(branch_gpr s delta 0 (by decide)).trans args.lhsArg,
    (branch_gpr s delta 1 (by decide)).trans args.rhsArg,
    (branch_gpr s delta 2 (by decide)).trans args.modulusArg,
    (branch_gpr s delta 3 (by decide)).trans args.outputArg⟩

theorem Invocation.first_preserved_cursors {base : Addr} (call : Invocation base) :
    (afterFirstMultiply call.cpu).readReg64 .x19 = call.cpu.readReg64 .x1 ∧
      (afterFirstMultiply call.cpu).readReg64 .x20 = (poolRegion base).base := by
  let before := beforeFirstMultiply call.cpu
  let branch := firstMultiply call.cpu
  have frame := mul_registers branch
  obtain ⟨_, _, _, _, out, pool, _, _, _, _⟩ := call.first_arguments
  exact ⟨(frame.regs 19 (by decide)).trans ((branch_gpr before firstDisplacement 19 (by decide)).trans out),
    (frame.regs 20 (by decide)).trans ((branch_gpr before firstDisplacement 20 (by decide)).trans pool)⟩

theorem Invocation.upper_cursor {base : Addr} (call : Invocation base) :
    let before := beforeUpperMultiply call.cpu
    let stack := (localsRegion call.cpu).base
    let pool := (poolRegion base).base
    MultiplyCursor before (stack + 32) (pool + 104) pool (stack + 96) ∧
      before.mem = (afterFirstMultiply call.cpu).mem ∧ before.sp = stack ∧
      before.pc = base + 128 ∧ before.status = .Running ∧
      before.readReg64 .x19 = call.cpu.readReg64 .x1 ∧ before.readReg64 .x20 = pool := by
  obtain ⟨_, _, _, _, _, _, pc, live, stack⟩ := call.first_native_call
  obtain ⟨output, pool⟩ := call.first_preserved_cursors
  have args := mulUpper_arguments (afterFirstMultiply call.cpu)
  refine ⟨⟨args.first.trans (congrArg (· + 32) stack), args.second.trans (congrArg (· + 104) pool),
    args.third.trans pool, args.fourth.trans (congrArg (· + 96) stack)⟩, args.memory,
    args.stack.trans stack, (args.pc.trans (congrArg (· + 16) pc)).trans (by bv_omega),
    args.status.trans live, args.resultPointer.trans output, args.modulusPointer.trans pool⟩

theorem Invocation.upper_memory {base : Addr} (call : Invocation base) :
    (upperMultiply call.cpu).mem = (afterFirstMultiply call.cpu).mem :=
  ((linkedBranch_effect (beforeUpperMultiply call.cpu) upperDisplacement).memory).trans
    call.upper_cursor.2.1

theorem Invocation.upper_mul_inputs {base : Addr} (call : Invocation base) :
    MulInputs (upperMultiply call.cpu) := by
  let callee := upperMultiply call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  have args : MultiplyCursor callee (stack + 32) (pool + 104) pool (stack + 96) :=
    call.upper_cursor.1.branch upperDisplacement
  have grants : NativeGrants call.cpu.mem callee.mem := by
    change NativeGrants call.cpu.mem (upperMultiply call.cpu).mem
    rw [call.upper_memory]
    exact ⟨call.after_first_can_read, call.after_first_can_write⟩
  have same : SamePool base call.cpu.mem callee.mem := by
    change SamePool base call.cpu.mem (upperMultiply call.cpu).mem
    rw [call.upper_memory]
    exact fun p here => call.after_first_shared p (fun hit => call.stackPool _ ⟨hit, here⟩)
  apply call.multiply_operands callee grants same args.modulusArg
  · rw [args.lhsArg]
    exact call.stack_read_block grants 32 (by decide)
  · rw [args.rhsArg]
    exact call.pool_read_block grants 104 (by decide)
  · rw [args.rhsArg]
    have value := (congrArg Words.value (call.current_pool_limbs same 13 (by decide))).trans radix_cubed_words
    change (readLimbs callee.mem (pool + 104)).value = radix ^ 3 % order at value
    rw [value]
    exact Nat.mod_lt _ (by decide +kernel)
  · rw [args.outputArg]
    exact call.stack_write_block grants 96 (by decide)

theorem Invocation.upper_native_call {base : Addr} (call : Invocation base) :
    ∃ first middle events,
      LinkedRun base call.cpu first (afterFirstMultiply call.cpu) ∧
      LinkedRun base call.cpu
        (first ++ middle ++ instructionObservation (.bl upperDisplacement) (beforeUpperMultiply call.cpu) :: events)
        (afterUpperMultiply call.cpu) ∧
      events.length = 224 ∧ ScalarMul.ARM64.effect (upperMultiply call.cpu) (afterUpperMultiply call.cpu) ∧
      (afterUpperMultiply call.cpu).pc = base + 132 ∧
      (afterUpperMultiply call.cpu).status = .Running ∧
      (afterUpperMultiply call.cpu).sp = (localsRegion call.cpu).base := by
  obtain ⟨entryEvents, low, _, first, _, _, resume, _, _⟩ := call.first_native_call
  obtain ⟨_, _, stack, cursor, live, _, _⟩ := call.upper_cursor
  have ready : (runDecoded mulUpperArgs (afterFirstMultiply call.cpu)).status = .Running := live
  obtain ⟨middle, stage⟩ := replay_entry_fragment (off := 112) sites.2.2.1 resume
    (first.keeps_code (call.code .entry)) ready
  have advanced := first.append stage
  obtain ⟨steps, run, _, count, effect, endPC, awake, doneSP⟩ :=
    multiply_call (off := 128) cursor (by decide) sites.2.2.2.1
      (advanced.keeps_code (call.code .entry)) (advanced.keeps_code (call.code .multiply)) live call.upper_mul_inputs
  exact ⟨entryEvents ++ instructionObservation (.bl firstDisplacement) (beforeFirstMultiply call.cpu) :: low,
    middle, steps, first, advanced.append run, count, effect, endPC, awake, doneSP.trans stack⟩

end Crypto.Ed25519.ScalarReduce.ARM64
