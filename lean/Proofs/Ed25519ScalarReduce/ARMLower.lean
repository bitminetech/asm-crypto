import Proofs.Ed25519ScalarReduce.ARMStart
import Proofs.Ed25519ScalarReduce.Arithmetic

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.ModMul (Modulus radix referenceBytes)
open Crypto.P256.ModMul.ARM64 (inverse)

theorem Invocation.pool_cell_before_first {base : Addr} (call : Invocation base)
    (off : Nat) (fits : off < 136) :
    (beforeFirstMultiply call.cpu).mem.cells ((poolRegion base).base + BitVec.ofNat 64 off) =
      call.cpu.mem.cells ((poolRegion base).base + BitVec.ofNat 64 off) := by
  have inside := caller_region_contains_offset (poolRegion base) call.pool.valid off fits
  rw [call.first_arguments.2.2.2.2.2.2.2.2.1]
  exact call.snapshots_shared _ (fun h => call.stackPool _ ⟨h, inside⟩)

theorem Invocation.pool_limbs_before_first {base : Addr} (call : Invocation base)
    (first : Nat) (within : first + 4 ≤ 17) :
    readLimbs (beforeFirstMultiply call.cpu).mem ((poolRegion base).base + BitVec.ofNat 64 (8 * first)) =
      modulusLimbs first := by
  trans readLimbs call.cpu.mem ((poolRegion base).base + BitVec.ofNat 64 (8 * first))
  · apply limbs_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.pool_cell_before_first _ (by have := i.isLt; omega)
  · exact call.pool_limbs first within

theorem Invocation.pool_inverse_before_first {base : Addr} (call : Invocation base) :
    (beforeFirstMultiply call.cpu).mem.read64 ((poolRegion base).base + 32#64) =
      BitVec.ofNat 64 negativeInverse := by
  trans call.cpu.mem.read64 ((poolRegion base).base + 32#64)
  · apply read64_eq_of_cells
    intro i
    rw [← show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.pool_cell_before_first _ (by have := i.isLt; omega)
  · exact (call.poolWords 4).trans (by decide +kernel)

theorem operands_from_arguments (s : Arm64.State)
    (lhs : ReadBlock s.mem (s.readReg64 .x0))
    (rhs : ReadBlock s.mem (s.readReg64 .x1))
    (constants : ReadBlock s.mem (s.readReg64 .x2))
    (readInverse : s.mem.canRead (s.readReg64 .x2 + 32#64) 8 = true)
    (valid : Modulus (readLimbs s.mem (s.readReg64 .x2)).value
      (s.mem.read64 (s.readReg64 .x2 + 32#64)).toNat)
    (output : WriteBlock s.mem (s.readReg64 .x3))
    (reduced : (readLimbs s.mem (s.readReg64 .x1)).value < (readLimbs s.mem (s.readReg64 .x2)).value) :
    MulInputs s := by
  obtain ⟨outPtr, lhsPtr, rhsPtr, modPtr, memory, _, _⟩ := ScalarMul.ARM64.reorder_effect s
  constructor
  · rwa [memory, lhsPtr]
  · rwa [memory, rhsPtr]
  · rwa [memory, modPtr]
  · rwa [memory, modPtr]
  · rwa [inverse, memory, modPtr]
  · rwa [memory, outPtr]
  · rwa [memory, rhsPtr, modPtr]

abbrev firstDisplacement : Addr := mulDelta - 108

def firstMultiply (s : Arm64.State) := linkedBranch (beforeFirstMultiply s) firstDisplacement

def afterFirstMultiply (s : Arm64.State) := ScalarMul.ARM64.execute (firstMultiply s)

set_option maxRecDepth 8192 in
theorem Invocation.first_mul_inputs {base : Addr} (call : Invocation base) :
    MulInputs (firstMultiply call.cpu) := by
  let before := beforeFirstMultiply call.cpu
  let branch := firstMultiply call.cpu
  let stack := (localsRegion call.cpu).base
  let pool := (poolRegion base).base
  obtain ⟨lhs, rhs, modulus, out, _, _, _, _, _, _⟩ := call.first_arguments
  have readBlock (p : Addr) (readable : ∀ off : Nat, off + 8 ≤ 32 →
      call.cpu.mem.canRead (p + BitVec.ofNat 64 off) 8 = true) : ReadBlock before.mem p := by
    have lane (off : Nat) (fits : off + 8 ≤ 32) := call.first_can_read _ _ (readable off fits)
    exact ⟨by simpa using lane 0 (by decide), lane 8 (by decide), lane 16 (by decide), lane 24 (by decide)⟩
  have leftRead : ReadBlock before.mem stack := by
    apply readBlock
    intro off fits
    exact (call.stack_access off 8 (by omega)).1
  have poolRead (start off : Nat) (fits : start + off + 8 ≤ 136) :
      before.mem.canRead (pool + BitVec.ofNat 64 start + BitVec.ofNat 64 off) 8 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.first_can_read _ _
      (caller_region_read _ _ call.pool.valid call.pool.read (start + off) 8 fits)
  have rightRead : ReadBlock before.mem (pool + 72) := by
    apply readBlock
    intro off fits
    change call.cpu.mem.canRead (pool + BitVec.ofNat 64 72 + BitVec.ofNat 64 off) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ call.pool.valid call.pool.read (72 + off) 8 (by
      change 72 + off + 8 ≤ 136
      omega)
  have modRead : ReadBlock before.mem pool := by
    apply readBlock
    intro off fits
    exact caller_region_read _ _ call.pool.valid call.pool.read off 8 (by change off + 8 ≤ 136; omega)
  have outWrite : WriteBlock before.mem (stack + 64) := by
    have lane (off : Nat) (fits : off + 8 ≤ 32) :
        before.mem.canWrite (stack + 64 + BitVec.ofNat 64 off) 8 = true := by
      change before.mem.canWrite (stack + BitVec.ofNat 64 64 + BitVec.ofNat 64 off) 8 = true
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.first_can_write _ _ (call.stack_access (64 + off) 8 (by omega)).2
    exact ⟨by simpa using lane 0 (by decide), lane 8 (by decide), lane 16 (by decide), lane 24 (by decide)⟩
  have modulusValue : (readLimbs before.mem pool).value = order := by
    simpa [pool, order_words] using congrArg Words.value (call.pool_limbs_before_first 0 (by decide))
  have rhsValue : (readLimbs before.mem (pool + 72)).value = radix ^ 2 % order := by
    exact (congrArg Words.value (call.pool_limbs_before_first 9 (by decide))).trans radix_squared_words
  have memory : branch.mem = before.mem := (linkedBranch_effect before firstDisplacement).memory
  have b0 : branch.readReg64 .x0 = stack := (branch_gpr before firstDisplacement 0 (by decide)).trans lhs
  have b1 : branch.readReg64 .x1 = pool + 72 := (branch_gpr before firstDisplacement 1 (by decide)).trans rhs
  have b2 : branch.readReg64 .x2 = pool := (branch_gpr before firstDisplacement 2 (by decide)).trans modulus
  have b3 : branch.readReg64 .x3 = stack + 64 := (branch_gpr before firstDisplacement 3 (by decide)).trans out
  apply operands_from_arguments branch
  · simpa only [memory, b0] using leftRead
  · simpa only [memory, b1] using rightRead
  · simpa only [memory, b2] using modRead
  · rw [memory, b2]
    simpa using poolRead 0 32 (by decide)
  · rw [memory, b2, modulusValue, call.pool_inverse_before_first]
    exact modulus_valid
  · rwa [memory, b3]
  · rw [memory, b1, b2, rhsValue, modulusValue]
    exact Nat.mod_lt _ (by decide +kernel)

theorem Invocation.first_native_call {base : Addr} (call : Invocation base) :
    ∃ entryEvents events,
      LinkedRun base call.cpu entryEvents (beforeFirstMultiply call.cpu) ∧
      LinkedRun base call.cpu
        (entryEvents ++ instructionObservation (.bl firstDisplacement) (beforeFirstMultiply call.cpu) :: events)
        (afterFirstMultiply call.cpu) ∧
      events.length = 224 ∧
      ScalarMul.ARM64.effect (firstMultiply call.cpu) (afterFirstMultiply call.cpu) ∧
      (afterFirstMultiply call.cpu).pc = base + 112 ∧
      (afterFirstMultiply call.cpu).status = .Running ∧
      (afterFirstMultiply call.cpu).sp = (localsRegion call.cpu).base := by
  obtain ⟨events, path⟩ := call.first_prefix_replays
  obtain ⟨_, _, _, _, _, _, sp, pc, _, live⟩ := call.first_arguments
  have loadEntry := path.keeps_code (call.code .entry)
  have loadMultiply := path.keeps_code (call.code .multiply)
  obtain ⟨steps, run, _, count, effect, resume, outputLive, outputSp⟩ :=
    multiply_call (off := 108) pc (by decide) sites.2.1 loadEntry loadMultiply live call.first_mul_inputs
  exact ⟨events, steps, path, path.append run, count, effect, resume, outputLive, outputSp.trans sp⟩

end Crypto.Ed25519.ScalarReduce.ARM64
