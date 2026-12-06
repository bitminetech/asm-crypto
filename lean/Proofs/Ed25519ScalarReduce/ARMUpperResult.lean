import Proofs.Ed25519ScalarReduce.ARMUpper

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Ed25519.PublicKey.ARM64 (decoded_keepsReadable decoded_keepsWritable)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (radix referenceBytes)
open EthLib.Base.ByteOrder (toLE)

theorem read_slot_after_write {base : Addr} (call : Invocation base) (m : Arm64.Memory) (words : Words)
    (source dest : Nat) (sourceFits : source + 32 ≤ 224) (destFits : dest + 32 ≤ 224)
    (disjoint : (stackSlot call.cpu source).Disjoint (stackSlot call.cpu dest)) :
    readLimbs (writeLimbs m (stackSlot call.cpu dest).base words) (stackSlot call.cpu source).base =
      readLimbs m (stackSlot call.cpu source).base := by
  apply limbs_of_cells
  intro i
  have valid := regionSlice_valid (localsRegion call.cpu) source 32 call.stack.valid sourceFits
  have inside := caller_region_contains_offset (stackSlot call.cpu source) valid i.val i.isLt
  exact write_slot_outside call m words dest destFits _ (fun hit => disjoint _ ⟨inside, hit⟩)

theorem Invocation.high_half_after_first {base : Addr} (call : Invocation base) :
    readLimbs (afterFirstMultiply call.cpu).mem ((localsRegion call.cpu).base + 32) =
      highHalf call.cpu := by
  obtain ⟨words, lower⟩ := call.lower_result
  rw [lower.memory]
  have noOverlap := slots_separate call 32 64 (by decide) (by decide)
  exact (read_slot_after_write call _ words 32 64 (by decide) (by decide) noOverlap).trans call.high_copied

structure UpperResult {base : Addr} (call : Invocation base) (words : Words) : Prop where
  memory : (afterUpperMultiply call.cpu).mem =
    writeLimbs (afterFirstMultiply call.cpu).mem ((localsRegion call.cpu).base + 96) words
  encoded : toLE 32 words.value = referenceBytes (toLE 32 order)
    (toLE 32 (highHalf call.cpu).value) (toLE 32 (radix ^ 3 % order))

set_option maxHeartbeats 2500000 in
theorem Invocation.upper_result {base : Addr} (call : Invocation base) :
    ∃ words, UpperResult call words := by
  let callee := upperMultiply call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  have args : MultiplyCursor callee (stack + 32) (pool + 104) pool (stack + 96) :=
    call.upper_cursor.1.branch upperDisplacement
  obtain ⟨_, _, _, _, _, _, effect, _, _, _⟩ := call.upper_native_call
  obtain ⟨words, written, result, _, _, _⟩ := effect
  have memory : callee.mem = (afterFirstMultiply call.cpu).mem := call.upper_memory
  have same : SamePool base call.cpu.mem callee.mem := by
    rw [memory]
    exact fun p here => call.after_first_shared p (fun hit => call.stackPool _ ⟨hit, here⟩)
  have right := (congrArg Words.value (call.current_pool_limbs same 13 (by decide))).trans radix_cubed_words
  change (readLimbs callee.mem (pool + 104)).value = radix ^ 3 % order at right
  have modulus := call.actual_modulus same
  have left : readLimbs callee.mem (stack + 32) = highHalf call.cpu := by
    rw [memory]
    exact call.high_half_after_first
  change (afterUpperMultiply call.cpu).mem = writeLimbs callee.mem (callee.readReg64 .x3) words at written
  rw [args.outputArg, memory] at written
  refine ⟨words, ⟨written, ?_⟩⟩
  change toLE 32 words.value = referenceBytes (toLE 32 (readLimbs callee.mem (callee.readReg64 .x2)).value)
    (toLE 32 (readLimbs callee.mem (callee.readReg64 .x0)).value)
    (toLE 32 (readLimbs callee.mem (callee.readReg64 .x1)).value) at result
  rwa [args.modulusArg, args.lhsArg, args.rhsArg, modulus, left, right] at result

theorem Invocation.after_upper_grants {base : Addr} (call : Invocation base) :
    NativeGrants call.cpu.mem (afterUpperMultiply call.cpu).mem := by
  constructor
  · intro p bytes readable
    apply decoded_keepsReadable _ _ _ _ (by decide +kernel)
    rw [call.upper_memory]
    exact call.after_first_can_read p bytes readable
  · intro p bytes writable
    apply decoded_keepsWritable _ _ _ _ (by decide +kernel)
    rw [call.upper_memory]
    exact call.after_first_can_write p bytes writable

set_option maxHeartbeats 2500000 in
theorem Invocation.after_upper_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p) :
    (afterUpperMultiply call.cpu).mem.cells p = call.cpu.mem.cells p := by
  obtain ⟨words, result⟩ := call.upper_result
  rw [result.memory]
  have outsideSlot : ¬ (stackSlot call.cpu 96).Contains p :=
    fun hit => outside (slot_inside call 96 32 (by decide) p hit)
  exact (write_slot_outside call _ words 96 (by decide) p outsideSlot).trans (call.after_first_shared p outside)

theorem Invocation.lower_words_preserved {base : Addr} (call : Invocation base) {low high : Words}
    (lower : LowerResult call low) (upper : UpperResult call high) :
    readLimbs (afterUpperMultiply call.cpu).mem ((localsRegion call.cpu).base + 64) = low := by
  rw [upper.memory]
  have noOverlap := slots_separate call 64 96 (by decide) (by decide)
  have unchanged := read_slot_after_write call (afterFirstMultiply call.cpu).mem high 64 96 (by decide) (by decide) noOverlap
  change readLimbs (writeLimbs (afterFirstMultiply call.cpu).mem ((localsRegion call.cpu).base + 96) high)
    ((localsRegion call.cpu).base + 64) =
      readLimbs (afterFirstMultiply call.cpu).mem ((localsRegion call.cpu).base + 64) at unchanged
  rw [unchanged, lower.memory, read_written]

theorem Invocation.upper_words_written {base : Addr} (call : Invocation base) {high : Words}
    (upper : UpperResult call high) :
    readLimbs (afterUpperMultiply call.cpu).mem ((localsRegion call.cpu).base + 96) = high := by
  rw [upper.memory, read_written]

end Crypto.Ed25519.ScalarReduce.ARM64
