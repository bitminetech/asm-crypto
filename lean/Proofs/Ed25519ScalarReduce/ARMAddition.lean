import Proofs.Ed25519ScalarReduce.ARMUpperResult

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect decoded_keepsReadable decoded_keepsWritable)
open Crypto.P256.ModAdd (Words selectLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.Ed25519.ScalarAdd.ARM64 (Access)

def beforeAddition (s : Arm64.State) := runDecoded addArgs (afterUpperMultiply s)
abbrev additionDisplacement : Addr := addDelta - 148
def addition (s : Arm64.State) := linkedBranch (beforeAddition s) additionDisplacement
def afterAddition (s : Arm64.State) := Crypto.Ed25519.ScalarAdd.ARM64.execute (addition s)

theorem Invocation.upper_preserved_cursors {base : Addr} (call : Invocation base) :
    (afterUpperMultiply call.cpu).readReg64 .x19 = call.cpu.readReg64 .x1 ∧
      (afterUpperMultiply call.cpu).readReg64 .x20 = (poolRegion base).base := by
  let before := beforeUpperMultiply call.cpu
  have frame := mul_registers (upperMultiply call.cpu)
  obtain ⟨_, _, _, _, _, out, pool⟩ := call.upper_cursor
  exact ⟨(frame.regs 19 (by decide)).trans ((branch_gpr before upperDisplacement 19 (by decide)).trans out),
    (frame.regs 20 (by decide)).trans ((branch_gpr before upperDisplacement 20 (by decide)).trans pool)⟩

theorem Invocation.addition_cursor {base : Addr} (call : Invocation base) :
    let before := beforeAddition call.cpu
    let stack := (localsRegion call.cpu).base
    let pool := (poolRegion base).base
    before.readReg64 .x0 = stack + 64 ∧ before.readReg64 .x1 = stack + 96 ∧
      before.readReg64 .x2 = pool ∧ before.readReg64 .x3 = stack ∧
      before.mem = (afterUpperMultiply call.cpu).mem ∧ before.sp = stack ∧
      before.pc = base + 148 ∧ before.status = .Running ∧
      before.readReg64 .x19 = call.cpu.readReg64 .x1 ∧ before.readReg64 .x20 = pool := by
  obtain ⟨_, _, _, _, _, _, _, cursor, live, stack⟩ := call.upper_native_call
  obtain ⟨output, pool⟩ := call.upper_preserved_cursors
  have args := add_arguments (afterUpperMultiply call.cpu)
  exact ⟨args.first.trans (congrArg (· + 64) stack), args.second.trans (congrArg (· + 96) stack),
    args.third.trans pool, args.fourth.trans stack, args.memory,
    args.stack.trans stack, (args.pc.trans (congrArg (· + 16) cursor)).trans (by bv_omega),
    args.status.trans live, args.resultPointer.trans output, args.modulusPointer.trans pool⟩

theorem Invocation.addition_memory {base : Addr} (call : Invocation base) :
    (addition call.cpu).mem = (afterUpperMultiply call.cpu).mem := by
  exact ((linkedBranch_effect (beforeAddition call.cpu) additionDisplacement).memory).trans
    call.addition_cursor.2.2.2.2.1

private theorem add_read_block {m : Arm64.Memory} {p : Addr}
    (h : Crypto.P256.ModAdd.ARM64.ReadBlock m p) : Crypto.Ed25519.ScalarAdd.ARM64.ReadBlock m p :=
  ⟨h.first, h.second, h.third, h.fourth⟩

private theorem add_write_block {m : Arm64.Memory} {p : Addr}
    (h : Crypto.P256.ModAdd.ARM64.WriteBlock m p) : Crypto.Ed25519.ScalarAdd.ARM64.WriteBlock m p :=
  ⟨h.first, h.second, h.third, h.fourth⟩

theorem Invocation.addition_inputs {base : Addr} (call : Invocation base) : Access (addition call.cpu) := by
  let before := beforeAddition call.cpu
  let callee := addition call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  obtain ⟨low, high, modulus, output, _, _, _, _, _, _⟩ := call.addition_cursor
  have b0 : callee.readReg64 .x0 = stack + 64 := (branch_gpr before additionDisplacement 0 (by decide)).trans low
  have b1 : callee.readReg64 .x1 = stack + 96 := (branch_gpr before additionDisplacement 1 (by decide)).trans high
  have b2 : callee.readReg64 .x2 = pool := (branch_gpr before additionDisplacement 2 (by decide)).trans modulus
  have b3 : callee.readReg64 .x3 = stack := (branch_gpr before additionDisplacement 3 (by decide)).trans output
  have memory : callee.mem = (afterUpperMultiply call.cpu).mem := call.addition_memory
  have grants := call.after_upper_grants
  change Access callee
  constructor
  · rw [memory, b0]
    exact add_read_block (call.stack_read_block grants 64 (by decide))
  · rw [memory, b1]
    exact add_read_block (call.stack_read_block grants 96 (by decide))
  · rw [memory, b2]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using add_read_block (call.pool_read_block grants 0 (by decide))
  · rw [memory, b3]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using add_write_block (call.stack_write_block grants 0 (by decide))

theorem Invocation.addition_native_call {base : Addr} (call : Invocation base) :
    ∃ events, LinkedRun base call.cpu events (afterAddition call.cpu) ∧
      (afterAddition call.cpu).mem = writeLimbs (afterUpperMultiply call.cpu).mem (localsRegion call.cpu).base
        (selectLimbs
          (readLimbs (afterUpperMultiply call.cpu).mem ((localsRegion call.cpu).base + 64))
          (readLimbs (afterUpperMultiply call.cpu).mem ((localsRegion call.cpu).base + 96))
          (readLimbs (afterUpperMultiply call.cpu).mem (poolRegion base).base)) ∧
      (afterAddition call.cpu).pc = base + 152 ∧ (afterAddition call.cpu).status = .Running ∧
      (afterAddition call.cpu).sp = (localsRegion call.cpu).base := by
  obtain ⟨_, _, _, _, whole, _, _, pc, _, _⟩ := call.upper_native_call
  obtain ⟨low, high, modulus, output, sameMem, stack, cursor, live, _, _⟩ := call.addition_cursor
  have ready : (runDecoded addArgs (afterUpperMultiply call.cpu)).status = .Running := live
  obtain ⟨_, part⟩ := replay_entry_fragment (off := 132) sites.2.2.2.2.1 pc
    (whole.keeps_code (call.code .entry)) ready
  have advanced := whole.append part
  obtain ⟨_, run, _, _, memory, resume, awake, doneSP⟩ :=
    addition_call (off := 148) cursor (by decide) sites.2.2.2.2.2.1
      (advanced.keeps_code (call.code .entry)) (advanced.keeps_code (call.code .addition)) live call.addition_inputs
  exact ⟨_, advanced.append run, by simpa only [sameMem, output, low, high, modulus] using memory,
    resume, awake, doneSP.trans stack⟩

theorem Invocation.after_addition_grants {base : Addr} (call : Invocation base) :
    NativeGrants call.cpu.mem (afterAddition call.cpu).mem := by
  constructor
  · intro p bytes readable
    apply decoded_keepsReadable _ _ _ _ (by decide +kernel)
    rw [call.addition_memory]
    exact call.after_upper_grants.read p bytes readable
  · intro p bytes writable
    apply decoded_keepsWritable _ _ _ _ (by decide +kernel)
    rw [call.addition_memory]
    exact call.after_upper_grants.write p bytes writable

theorem Invocation.after_addition_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p) :
    (afterAddition call.cpu).mem.cells p = call.cpu.mem.cells p := by
  obtain ⟨_, _, memory, _, _, _⟩ := call.addition_native_call
  rw [memory]
  have outsideSlot : ¬ (stackSlot call.cpu 0).Contains p :=
    fun hit => outside (slot_inside call 0 32 (by decide) p hit)
  let mem := (afterUpperMultiply call.cpu).mem
  let stack := (localsRegion call.cpu).base
  let words := selectLimbs (readLimbs mem (stack + 64)) (readLimbs mem (stack + 96))
    (readLimbs mem (poolRegion base).base)
  have same := write_slot_outside call mem words 0 (by decide) p outsideSlot
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at same
  exact same.trans (call.after_upper_shared p outside)

end Crypto.Ed25519.ScalarReduce.ARM64
