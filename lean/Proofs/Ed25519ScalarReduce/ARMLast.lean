import Proofs.Ed25519ScalarReduce.ARMSum
import Proofs.Ed25519ScalarReduce.ARMFinalize

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect decoded_keepsReadable decoded_keepsWritable)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (radix referenceBytes)
open EthLib.Base.ByteOrder (toLE)

def beforeFinalMultiply (s : Arm64.State) := runDecoded finalArgs (afterAddition s)
abbrev finalDisplacement : Addr := mulDelta - 188
def finalMultiply (s : Arm64.State) := linkedBranch (beforeFinalMultiply s) finalDisplacement
def afterFinalMultiply (s : Arm64.State) := ScalarMul.ARM64.execute (finalMultiply s)

theorem Invocation.add_preserved_cursors {base : Addr} (call : Invocation base) :
    (afterAddition call.cpu).readReg64 .x19 = call.cpu.readReg64 .x1 ∧
      (afterAddition call.cpu).readReg64 .x20 = (poolRegion base).base := by
  let before := beforeAddition call.cpu
  have frame := add_registers (addition call.cpu)
  obtain ⟨_, _, _, _, _, _, _, _, out, pool⟩ := call.addition_cursor
  exact ⟨(frame.regs 19 (by decide)).trans ((branch_gpr before additionDisplacement 19 (by decide)).trans out),
    (frame.regs 20 (by decide)).trans ((branch_gpr before additionDisplacement 20 (by decide)).trans pool)⟩

theorem Invocation.final_cursor {base : Addr} (call : Invocation base) :
    let before := beforeFinalMultiply call.cpu
    let stack := (localsRegion call.cpu).base
    let pool := (poolRegion base).base
    MultiplyCursor before stack (stack + 32) pool (outputRegion call.cpu).base ∧
      before.mem = writeLimbs (afterAddition call.cpu).mem (stack + 32) oneWords ∧
      before.sp = stack ∧ before.pc = base + 188 ∧ before.status = .Running := by
  obtain ⟨_, _, _, pc, live, sp⟩ := call.addition_native_call
  obtain ⟨output, pool⟩ := call.add_preserved_cursors
  let s := afterAddition call.cpu
  let stack := (localsRegion call.cpu).base
  have write (off : Nat) (fits : off + 8 ≤ 224) : s.mem.canWrite (stack + BitVec.ofNat 64 off) 8 = true :=
    call.after_addition_grants.write _ _ (call.stack_access off 8 fits).2
  have args := final_arguments s
    (by rw [show s.sp = stack from sp]; exact write 32 (by decide))
    (by rw [show s.sp = stack from sp]; exact write 40 (by decide))
    (by rw [show s.sp = stack from sp]; exact write 48 (by decide))
    (by rw [show s.sp = stack from sp]; exact write 56 (by decide))
  refine ⟨⟨args.first.trans sp, args.second.trans (congrArg (· + 32) sp),
    args.third.trans pool, args.fourth.trans output⟩, ?_, args.stack.trans sp,
    (args.pc.trans (congrArg (· + 36) pc)).trans (by bv_omega), args.status.trans live⟩
  exact args.memory.trans (congrArg (fun ptr => writeLimbs s.mem (ptr + 32) oneWords) sp)

theorem Invocation.final_setup_grants {base : Addr} (call : Invocation base) :
    NativeGrants call.cpu.mem (finalMultiply call.cpu).mem := by
  rw [show (finalMultiply call.cpu).mem = (beforeFinalMultiply call.cpu).mem
    from (linkedBranch_effect _ _).memory]
  constructor
  · intro p bytes readable
    apply decoded_keepsReadable _ _ _ _ (by decide +kernel)
    exact call.after_addition_grants.read p bytes readable
  · intro p bytes writable
    apply decoded_keepsWritable _ _ _ _ (by decide +kernel)
    exact call.after_addition_grants.write p bytes writable

theorem Invocation.final_literal_memory {base : Addr} (call : Invocation base) :
    (finalMultiply call.cpu).mem = writeLimbs (afterAddition call.cpu).mem
      ((localsRegion call.cpu).base + 32) oneWords :=
  ((linkedBranch_effect (beforeFinalMultiply call.cpu) finalDisplacement).memory).trans call.final_cursor.2.1

theorem Invocation.final_setup_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p) :
    (finalMultiply call.cpu).mem.cells p = call.cpu.mem.cells p := by
  rw [call.final_literal_memory]
  have outsideSlot : ¬ (stackSlot call.cpu 32).Contains p :=
    fun hit => outside (slot_inside call 32 32 (by decide) p hit)
  exact (write_slot_outside call _ oneWords 32 (by decide) p outsideSlot).trans
    (call.after_addition_shared p outside)

theorem Invocation.final_pool {base : Addr} (call : Invocation base) :
    SamePool base call.cpu.mem (finalMultiply call.cpu).mem :=
  fun p here => call.final_setup_shared p (fun hit => call.stackPool _ ⟨hit, here⟩)

theorem Invocation.final_inputs {base : Addr} (call : Invocation base) :
    MulInputs (finalMultiply call.cpu) := by
  let callee := finalMultiply call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  have args : MultiplyCursor callee stack (stack + 32) pool (outputRegion call.cpu).base :=
    call.final_cursor.1.branch finalDisplacement
  have grants := call.final_setup_grants
  apply call.multiply_operands callee grants call.final_pool args.modulusArg
  · rw [args.lhsArg]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using call.stack_read_block grants 0 (by decide)
  · rw [args.rhsArg]
    exact call.stack_read_block grants 32 (by decide)
  · rw [args.rhsArg, call.final_literal_memory, read_written]
    decide +kernel
  · rw [args.outputArg]
    exact call.output_write_block grants

theorem Invocation.final_native_call {base : Addr} (call : Invocation base) :
    ∃ events, LinkedRun base call.cpu events (afterFinalMultiply call.cpu) ∧
      ScalarMul.ARM64.effect (finalMultiply call.cpu) (afterFinalMultiply call.cpu) ∧
      (afterFinalMultiply call.cpu).pc = base + 192 ∧
      (afterFinalMultiply call.cpu).status = .Running ∧
      (afterFinalMultiply call.cpu).sp = (localsRegion call.cpu).base := by
  obtain ⟨_, whole, _, pc, _, _⟩ := call.addition_native_call
  obtain ⟨_, _, sp, cursor, live⟩ := call.final_cursor
  have ready : (runDecoded finalArgs (afterAddition call.cpu)).status = .Running := live
  obtain ⟨_, part⟩ := replay_entry_fragment (off := 152) sites.2.2.2.2.2.2.1 pc
    (whole.keeps_code (call.code .entry)) ready
  have advanced := whole.append part
  obtain ⟨_, run, _, _, effect, resume, awake, stack⟩ :=
    multiply_call (off := 188) cursor (by decide) sites.2.2.2.2.2.2.2.1
      (advanced.keeps_code (call.code .entry)) (advanced.keeps_code (call.code .multiply)) live call.final_inputs
  exact ⟨_, advanced.append run, effect, resume, awake, stack.trans sp⟩

theorem Invocation.final_output {base : Addr} (call : Invocation base) :
    ∃ words : Words,
      (afterFinalMultiply call.cpu).mem = writeLimbs (finalMultiply call.cpu).mem (outputRegion call.cpu).base words ∧
      toLE 32 words.value = reference (toLE 32 (lowHalf call.cpu).value ++ toLE 32 (highHalf call.cpu).value) := by
  let callee := finalMultiply call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  have args : MultiplyCursor callee stack (stack + 32) pool (outputRegion call.cpu).base :=
    call.final_cursor.1.branch finalDisplacement
  obtain ⟨_, _, effect, _, _, _⟩ := call.final_native_call
  obtain ⟨words, memory, encoded, _, _, _⟩ := effect
  obtain ⟨sum, stored, _, sumEncoded⟩ := call.addition_sum
  have modulus : (readLimbs callee.mem pool).value = order := call.actual_modulus call.final_pool
  have one : readLimbs callee.mem (stack + 32) = oneWords := by
    rw [call.final_literal_memory, read_written]
  have unchanged := read_slot_after_write call (afterAddition call.cpu).mem oneWords 0 32 (by decide) (by decide)
    (slots_separate call 0 32 (by decide) (by decide))
  have sumIn : readLimbs callee.mem stack = sum := by
    rw [call.final_literal_memory]
    simpa only [stackSlot, regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero, stored] using unchanged
  change (afterFinalMultiply call.cpu).mem = writeLimbs callee.mem (callee.readReg64 .x3) words at memory
  change toLE 32 words.value = referenceBytes (toLE 32 (readLimbs callee.mem (callee.readReg64 .x2)).value)
    (toLE 32 (readLimbs callee.mem (callee.readReg64 .x0)).value)
    (toLE 32 (readLimbs callee.mem (callee.readReg64 .x1)).value) at encoded
  refine ⟨words, by simpa only [args.outputArg] using memory, ?_⟩
  rw [args.modulusArg, args.lhsArg, args.rhsArg, modulus, sumIn, one, sumEncoded] at encoded
  exact encoded.trans (threeMontgomeryCalls (toLE 32 (lowHalf call.cpu).value) (toLE 32 (highHalf call.cpu).value))

end Crypto.Ed25519.ScalarReduce.ARM64
