import Proofs.Ed25519ScalarReduce.ARMLower

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch_effect decoded_keepsReadable decoded_keepsWritable)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModMul (radix referenceBytes)
open EthLib.Base.ByteOrder (toLE)

theorem read_written (m : Arm64.Memory) (p : Addr) (words : Words) :
    readLimbs (writeLimbs m p words) p = words := by
  have lane (i : Nat) (fits : i < 4) :
      (writeLimbs m p words).read64 (p + BitVec.ofNat 64 (8 * i)) = wordAt words i :=
    writeWords_word _ _ _ _ _ fits (by decide)
  have first : (writeLimbs m p words).read64 p = words.low := by
    simpa [wordAt] using lane 0 (by decide)
  have second := lane 1 (by decide)
  have third := lane 2 (by decide)
  have fourth := lane 3 (by decide)
  cases words
  simp only [readLimbs, first, second, third, fourth, wordAt, Nat.reduceMul]

theorem write_slot_outside {base : Addr} (call : Invocation base) (m : Arm64.Memory) (words : Words)
    (off : Nat) (fits : off + 32 ≤ 224) (p : Addr)
    (outside : ¬ (regionSlice (localsRegion call.cpu) off 32).Contains p) :
    (writeLimbs m ((localsRegion call.cpu).base + BitVec.ofNat 64 off) words).cells p = m.cells p := by
  have unchanged := caller_outside_delta _ (regionSlice_valid _ _ _ call.stack.valid fits) p outside
  exact writeWords_outside _ _ _ 4 p unchanged

def lowHalf (s : Arm64.State) : Words := readLimbs s.mem (s.readReg64 .x0)
def highHalf (s : Arm64.State) : Words := readLimbs s.mem (s.readReg64 .x0 + 32)

structure LowerResult {base : Addr} (call : Invocation base) (words : Words) : Prop where
  memory : (afterFirstMultiply call.cpu).mem =
    writeLimbs (afterSnapshots call.cpu).mem ((localsRegion call.cpu).base + 64) words
  encoded : toLE 32 words.value = referenceBytes (toLE 32 order)
    (toLE 32 (lowHalf call.cpu).value) (toLE 32 (radix ^ 2 % order))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem Invocation.lower_result {base : Addr} (call : Invocation base) :
    ∃ words, LowerResult call words := by
  let before := beforeFirstMultiply call.cpu
  let branch := firstMultiply call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  obtain ⟨lhs, rhs, modulus, out, _, _, _, _, prepared, _⟩ := call.first_arguments
  obtain ⟨_, _, _, _, _, effect, _, _, _⟩ := call.first_native_call
  obtain ⟨words, written, result, _, _, _⟩ := effect
  have memory : branch.mem = before.mem := (linkedBranch_effect before firstDisplacement).memory
  have b0 : branch.readReg64 .x0 = stack := (branch_gpr before firstDisplacement 0 (by decide)).trans lhs
  have b1 : branch.readReg64 .x1 = pool + 72 := (branch_gpr before firstDisplacement 1 (by decide)).trans rhs
  have b2 : branch.readReg64 .x2 = pool := (branch_gpr before firstDisplacement 2 (by decide)).trans modulus
  have b3 : branch.readReg64 .x3 = stack + 64 := (branch_gpr before firstDisplacement 3 (by decide)).trans out
  have input : readLimbs (afterSnapshots call.cpu).mem stack = lowHalf call.cpu := by
    simpa only [stackSlot, inputHalf, regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero, inputRegion, lowHalf]
      using call.low_remains
  have m : (readLimbs before.mem pool).value = order := by
    simpa [pool, order_words] using congrArg Words.value (call.pool_limbs_before_first 0 (by decide))
  have c : (readLimbs before.mem (pool + 72)).value = radix ^ 2 % order :=
    (congrArg Words.value (call.pool_limbs_before_first 9 (by decide))).trans radix_squared_words
  have inputWords : readLimbs before.mem stack = lowHalf call.cpu :=
    (congrArg (fun mem => readLimbs mem stack) prepared).trans input
  change (afterFirstMultiply call.cpu).mem = writeLimbs branch.mem (branch.readReg64 .x3) words at written
  rw [memory, b3, prepared] at written
  refine ⟨words, ⟨written, ?_⟩⟩
  change toLE 32 words.value = referenceBytes (toLE 32 (readLimbs branch.mem (branch.readReg64 .x2)).value)
    (toLE 32 (readLimbs branch.mem (branch.readReg64 .x0)).value)
    (toLE 32 (readLimbs branch.mem (branch.readReg64 .x1)).value) at result
  rwa [memory, b0, b1, b2, m, c, inputWords] at result

theorem Invocation.after_first_can_read {base : Addr} (call : Invocation base) (p : Addr) (bytes : Nat)
    (read : call.cpu.mem.canRead p bytes = true) :
    (afterFirstMultiply call.cpu).mem.canRead p bytes = true := by
  apply decoded_keepsReadable _ _ _ _ (by decide +kernel)
  have branch : (firstMultiply call.cpu).mem = (beforeFirstMultiply call.cpu).mem :=
    (linkedBranch_effect _ _).memory
  rw [branch]
  exact call.first_can_read p bytes read

theorem Invocation.after_first_can_write {base : Addr} (call : Invocation base) (p : Addr) (bytes : Nat)
    (write : call.cpu.mem.canWrite p bytes = true) :
    (afterFirstMultiply call.cpu).mem.canWrite p bytes = true := by
  apply decoded_keepsWritable _ _ _ _ (by decide +kernel)
  have branch : (firstMultiply call.cpu).mem = (beforeFirstMultiply call.cpu).mem :=
    (linkedBranch_effect _ _).memory
  rw [branch]
  exact call.first_can_write p bytes write

set_option maxHeartbeats 2500000 in
theorem Invocation.after_first_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p) :
    (afterFirstMultiply call.cpu).mem.cells p = call.cpu.mem.cells p := by
  obtain ⟨words, result⟩ := call.lower_result
  rw [result.memory]
  have outsideSlot : ¬ (regionSlice (localsRegion call.cpu) 64 32).Contains p := by
    intro hit
    exact outside (slot_inside call 64 32 (by decide) p hit)
  exact (write_slot_outside call _ words 64 (by decide) p outsideSlot).trans (call.snapshots_shared p outside)

end Crypto.Ed25519.ScalarReduce.ARM64
