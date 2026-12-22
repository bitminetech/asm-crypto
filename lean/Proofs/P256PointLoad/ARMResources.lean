import Proofs.P256PointLoad.ARMCall
import Proofs.P256PointLoad.Constants

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def localsRegion (s : State) : Region := ⟨s.sp, 128⟩

def resultRegion (s : State) : Region := ⟨s.readReg64 .x19, 96⟩

def poolRegion (s : State) : Region := ⟨s.readReg64 .x28, 304⟩

structure Readable (m : Memory) (region : Region) : Prop where
  valid : region.Valid
  read : ∀ p, region.Contains p → m.canRead p 1 = true

structure Writable (m : Memory) (region : Region) : Prop where
  valid : region.Valid
  write : ∀ p, region.Contains p → m.canWrite p 1 = true

structure WorkingMemory (s : State) : Prop where
  localsRead : Readable s.mem (localsRegion s)
  localsWrite : Writable s.mem (localsRegion s)
  resultRead : Readable s.mem (resultRegion s)
  resultWrite : Writable s.mem (resultRegion s)
  constants : Readable s.mem (poolRegion s)

private theorem read_slice (m : Memory) (region : Region) (grant : Readable m region)
    (offset : Nat) (fits : offset + 32 ≤ region.bytes) :
    ReadBlock m (region.base + BitVec.ofNat 64 offset) := by
  have window (limb : Nat) (within : limb + 8 ≤ 32) :=
    caller_region_read m region grant.valid grant.read (offset + limb) 8 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using window 0 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 8 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 16 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 24 (by decide)

private theorem write_slice (m : Memory) (region : Region) (grant : Writable m region)
    (offset : Nat) (fits : offset + 32 ≤ region.bytes) :
    WriteBlock m (region.base + BitVec.ofNat 64 offset) := by
  have window (limb : Nat) (within : limb + 8 ≤ 32) :=
    caller_region_write m region grant.valid grant.write (offset + limb) 8 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using window 0 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 8 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 16 (by decide)
  · simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 24 (by decide)

def readFits : FieldAddress → Prop
  | .stack offset => offset.toNat + 32 ≤ 128
  | .output offset => offset.toNat + 32 ≤ 96
  | .constant offset => offset.toNat + 32 ≤ 304
  | .coefficient => True

def writeFits : FieldAddress → Prop
  | .stack offset => offset.toNat + 32 ≤ 128
  | .output offset => offset.toNat + 32 ≤ 96
  | .constant _ | .coefficient => False

instance (slot : FieldAddress) : Decidable (readFits slot) := by cases slot <;> unfold readFits <;> infer_instance
instance (slot : FieldAddress) : Decidable (writeFits slot) := by cases slot <;> unfold writeFits <;> infer_instance

theorem call_fields_fit : ∀ call ∈ fieldCalls, writeFits call.output ∧ readFits call.lhs ∧ readFits call.rhs := by
  decide +kernel

private theorem coefficient_slot : ∀ call ∈ fieldCalls, call.rhs = .coefficient → call.first = 364 := by
  decide +kernel

private theorem lhs_slot : ∀ call ∈ fieldCalls, call.lhs ≠ .coefficient := by decide +kernel

private theorem read_argument (s : State) (grant : WorkingMemory s) (field : FieldAddress)
    (fits : readFits field) (coefficientAddress : field = .coefficient → s.pc + 0x10f4#64 = s.readReg64 .x28 + 272#64) :
    ReadBlock s.mem (argumentAt s field) := by
  cases field with
  | stack offset =>
    simpa only [argumentAt, localsRegion, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth] using
      read_slice s.mem (localsRegion s) grant.localsRead offset.toNat fits
  | output offset =>
    simpa only [argumentAt, resultRegion, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth] using
      read_slice s.mem (resultRegion s) grant.resultRead offset.toNat fits
  | constant offset =>
    simpa only [argumentAt, poolRegion, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth] using
      read_slice s.mem (poolRegion s) grant.constants offset.toNat fits
  | coefficient =>
    change ReadBlock s.mem (s.pc + 0x10f4#64)
    rw [coefficientAddress rfl]
    exact read_slice s.mem (poolRegion s) grant.constants 272 (by change 272 + 32 ≤ 304; decide)

theorem write_argument (s : State) (grant : WorkingMemory s) (field : FieldAddress)
    (fits : writeFits field) : WriteBlock s.mem (argumentAt s field) := by
  cases field with
  | stack offset =>
    simpa only [argumentAt, localsRegion, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth] using
      write_slice s.mem (localsRegion s) grant.localsWrite offset.toNat fits
  | output offset =>
    simpa only [argumentAt, resultRegion, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth] using
      write_slice s.mem (resultRegion s) grant.resultWrite offset.toNat fits
  | constant _ | coefficient => exact False.elim fits

structure FieldConstants (s : State) : Prop where
  prime : (fieldRead s .x28).value = PointLoad.prime
  inverse : (s.mem.read64 (s.readReg64 .x28 + 32#64)).toNat = 1

theorem call_resources {base : BitVec 64} (s : State) (slots : WorkingMemory s) (constants : FieldConstants s)
    (call : FieldCall) (selected : call ∈ fieldCalls) (pc : s.pc = base + BitVec.ofNat 64 call.first)
    (table : s.readReg64 .x28 = base + 0x1150#64)
    (right : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (argumentAt s call.rhs)).value < PointLoad.prime) :
    fieldAccess call.operation (fieldEntered call s) := by
  let entered := fieldEntered call s
  have view := field_entered_effect call s selected pc
  obtain ⟨dest, readLeft, readRight⟩ := call_fields_fit call selected
  have coefficientAddr (assigned : call.rhs = .coefficient) : s.pc + 0x10f4#64 = s.readReg64 .x28 + 272#64 := by
    rw [pc, table, coefficient_slot call selected assigned]
    simp only [BitVec.add_assoc]
    rfl
  have lhs : ReadBlock entered.mem (entered.readReg64 .x0) := by
    rw [view.memory, view.lhs]
    exact read_argument s slots call.lhs readLeft (fun impossible => (lhs_slot call selected impossible).elim)
  have rhs : ReadBlock entered.mem (entered.readReg64 .x1) := by
    rw [view.memory, view.rhs]
    exact read_argument s slots call.rhs readRight coefficientAddr
  have modulus : ReadBlock entered.mem (entered.readReg64 .x2) := by
    rw [view.memory, view.pool]
    simpa [poolRegion] using read_slice s.mem (poolRegion s) slots.constants 0 (by change 0 + 32 ≤ 304; decide)
  have output : WriteBlock entered.mem (entered.readReg64 .x3) := by
    rw [view.memory, view.output]
    exact write_argument s slots call.output dest
  have baseAccess : Crypto.Ed25519.ScalarAdd.ARM64.Access entered :=
    ⟨⟨lhs.first, lhs.second, lhs.third, lhs.fourth⟩,
      ⟨rhs.first, rhs.second, rhs.third, rhs.fourth⟩,
      ⟨modulus.first, modulus.second, modulus.third, modulus.fourth⟩,
      ⟨output.first, output.second, output.third, output.fourth⟩⟩
  cases operation : call.operation with
  | add => exact baseAccess
  | sub => exact baseAccess
  | mul =>
    have inverseWord : entered.mem.canRead (entered.readReg64 .x2 + 32#64) 8 = true := by
      rw [view.memory, view.pool]
      exact caller_region_read _ _ slots.constants.valid slots.constants.read 32 8 (by change 32 + 8 ≤ 304; decide)
    obtain ⟨d, l, r, m, mem, _, _⟩ := Crypto.Ed25519.ScalarMul.ARM64.reorder_effect entered
    constructor
    · rw [mem, l]; exact lhs
    · rw [mem, r]; exact rhs
    · rw [mem, m]; exact modulus
    · rw [mem, m]; exact inverseWord
    · rw [Crypto.P256.ModMul.ARM64.inverse, mem, m, view.memory, view.pool, constants.inverse]
      change Crypto.P256.ModMul.Modulus (fieldRead s .x28).value 1
      rw [constants.prime, ← prime_words_value]
      exact modulus_inverse
    · rw [mem, d]; exact output
    · rw [mem, r, m, view.memory, view.rhs, view.pool]
      change _ < (fieldRead s .x28).value
      rwa [constants.prime]

end Crypto.P256.PointLoad.ARM64
