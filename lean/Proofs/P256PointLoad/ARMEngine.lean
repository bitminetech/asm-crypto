import Proofs.P256PointLoad.ARMStarted

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

set_option maxRecDepth 19000
set_option maxHeartbeats 10500000

structure Engine {base : BitVec 64} (call : Invocation base) (s : State) : Prop where
  input : s.readReg64 .x20 = (inputAt call.cpu).base
  output : s.readReg64 .x19 = (outputAt call.cpu).base
  table : s.readReg64 .x28 = (tableAt base).base
  stack : s.sp = (stackAt call.cpu).base
  work : WorkingMemory s
  constants : FieldConstants s
  active : s.status = .Running
  code : ∀ routine, (imageAt base routine).CodeLoaded s.mem
  shared : ∀ region ∈ protectedInputs base call.cpu, ∀ p, region.Contains p → s.mem.cells p = call.cpu.mem.cells p
  saved : ∀ p, (savedRegion call.cpu).Contains p → s.mem.cells p = (frameMem call.cpu 96#64).cells p

structure Destination {base : BitVec 64} (call : Invocation base) (s : State) (field : FieldAddress) where
  region : Region
  baseArgument : region.base = argumentAt s field
  extent : region.bytes = 32
  valid : region.Valid
  shared : ∀ borrowedRegion ∈ protectedInputs base call.cpu, region.Disjoint borrowedRegion
  saved : region.Disjoint (savedRegion call.cpu)

private theorem saved_range (s : State) : savedRegion s = regionSlice (stackAt s) 128 96 := by
  rw [stackAt, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

def destination {base : BitVec 64} (c : Invocation base) {s : State} (state : Engine c s)
    (field : FieldAddress) (fits : writeFits field) : Destination c s field := by
  cases field with
  | stack offset =>
    have within : offset.toNat + 32 ≤ (stackAt c.cpu).bytes := by
      change offset.toNat + 32 ≤ 224
      change offset.toNat + 32 ≤ 128 at fits
      omega
    let area := regionSlice (stackAt c.cpu) offset.toNat 32
    have included := regionSlice_inside _ offset.toNat 32 c.localWrites.valid within
    have address : area.base = argumentAt s (.stack offset) := by
      simp [area, regionSlice, argumentAt, state.stack, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
    refine ⟨area, address, rfl, regionSlice_valid _ _ _ c.localWrites.valid within, ?_, ?_⟩
    · intro other shared p hit
      exact c.stackShared _ shared p ⟨included p hit.1, hit.2⟩
    · rw [saved_range]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ offset.toNat 32 128 96 c.localWrites.valid fits
        (by change 128 + 96 ≤ 224; decide)
  | output offset =>
    let area := regionSlice (outputAt c.cpu) offset.toNat 32
    have included := regionSlice_inside _ offset.toNat 32 c.targets.valid fits
    have address : area.base = argumentAt s (.output offset) := by
      simp [area, regionSlice, argumentAt, state.output, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zeroExtend_eq_setWidth]
    refine ⟨area, address, rfl, regionSlice_valid _ _ _ c.targets.valid fits, ?_, ?_⟩
    · intro other shared p hit
      exact c.outputShared _ shared p ⟨included p hit.1, hit.2⟩
    · intro p hit
      have inStack : (stackAt c.cpu).Contains p := by
        rw [saved_range] at hit
        exact regionSlice_inside _ 128 96 c.localWrites.valid (by change 128 + 96 ≤ 224; decide) p hit.2
      exact c.stackOutput p ⟨inStack, included p hit.1⟩
  | constant _ | coefficient => exact False.elim fits

private theorem readable_after (m : Memory) (read : Readable m region) (address : BitVec 64) (value : Words) :
    Readable (writeLimbs m address value) region :=
  ⟨read.valid, fun _ hit => writeWords_canRead _ _ _ _ _ _ (read.read _ hit)⟩

private theorem writable_after (m : Memory) (write : Writable m region) (address : BitVec 64) (value : Words) :
    Writable (writeLimbs m address value) region :=
  ⟨write.valid, fun _ hit => (writeWords_canWrite _ _ _ _ _ _).trans (write.write _ hit)⟩

structure EngineRegisters (s t : State) : Prop where
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  running : t.status = .Running

theorem engine_after_write {base : BitVec 64} {c : Invocation base} {s t : State}
    (state : Engine c s) {field : FieldAddress} (target : Destination c s field)
    {events : List InstructionObservation} (trace : LinkedExecution (imageAt base) s events t)
    (unchanged : EngineRegisters s t) (value : Words)
    (memory : t.mem = writeLimbs s.mem (argumentAt s field) value) : Engine c t := by
  have preserves (outer : Region) (disjoint : target.region.Disjoint outer) (p : BitVec 64) (inside : outer.Contains p) :
      t.mem.cells p = s.mem.cells p := by
    have outside : ¬target.region.Contains p := fun hit => disjoint p ⟨hit, inside⟩
    have distance := caller_outside_delta _ target.valid p outside
    rw [target.extent] at distance
    rw [memory, ← target.baseArgument]
    exact writeWords_outside _ _ _ 4 _ distance
  have preservedShared (region : Region) (shared : region ∈ protectedInputs base c.cpu) :
      ∀ p, region.Contains p → t.mem.cells p = s.mem.cells p := preserves region (target.shared region shared)
  have poolSame := preservedShared (tableAt base) (by simp [protectedInputs])
  have newTable : t.readReg64 .x28 = (tableAt base).base := unchanged.pool.trans state.table
  have retainsPrime : (fieldRead t .x28).value = PointLoad.prime := by
    have same := read_limbs_on c.constants.valid poolSame 0 (by change 0 + 32 ≤ 304; decide)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at same
    have stable : fieldRead t .x28 = fieldRead s .x28 := by simpa only [fieldRead, newTable, state.table] using same
    rw [stable]
    exact state.constants.prime
  have retainsInverse : (t.mem.read64 (t.readReg64 .x28 + 32#64)).toNat = 1 := by
    have same := read_word_on c.constants.valid poolSame 32 (by change 32 + 8 ≤ 304; decide)
    rw [newTable, same, ← state.table]
    exact state.constants.inverse
  have sp : t.sp = s.sp := unchanged.stack
  have output : t.readReg64 .x19 = s.readReg64 .x19 := unchanged.output
  have pool : t.readReg64 .x28 = s.readReg64 .x28 := unchanged.pool
  have localEq : localsRegion t = localsRegion s := by simp only [localsRegion, sp]
  have resultEq : resultRegion t = resultRegion s := by simp only [resultRegion, output]
  have poolEq : poolRegion t = poolRegion s := by simp only [poolRegion, pool]
  have work : WorkingMemory t := by
    constructor
    · rw [memory, localEq]; exact readable_after _ state.work.localsRead _ value
    · rw [memory, localEq]; exact writable_after _ state.work.localsWrite _ value
    · rw [memory, resultEq]; exact readable_after _ state.work.resultRead _ value
    · rw [memory, resultEq]; exact writable_after _ state.work.resultWrite _ value
    · rw [memory, poolEq]; exact readable_after _ state.work.constants _ value
  refine ⟨unchanged.input.trans state.input, unchanged.output.trans state.output, newTable,
    unchanged.stack.trans state.stack, work, ⟨retainsPrime, retainsInverse⟩, unchanged.running, ?_, ?_, ?_⟩
  · intro routine
    exact trace.keeps_code (state.code routine)
  · intro region isShared p inside
    exact (preservedShared _ isShared _ inside).trans (state.shared _ isShared _ inside)
  · intro p inside
    exact (preserves _ target.saved _ inside).trans (state.saved _ inside)

theorem engine_after_read {base : BitVec 64} {c : Invocation base} {s t : State} (state : Engine c s)
    (unchanged : EngineRegisters s t) (memory : t.mem = s.mem) : Engine c t := by
  have work : WorkingMemory t := by
    constructor <;> simpa only [memory, localsRegion, resultRegion, poolRegion, unchanged.stack,
      unchanged.output, unchanged.pool] using (by first
        | exact state.work.localsRead | exact state.work.localsWrite
        | exact state.work.resultRead | exact state.work.resultWrite | exact state.work.constants)
  have prime : (fieldRead t .x28).value = PointLoad.prime := by
    simpa only [fieldRead, memory, unchanged.pool] using state.constants.prime
  have inverse : (t.mem.read64 (t.readReg64 .x28 + 32#64)).toNat = 1 := by
    simpa only [memory, unchanged.pool] using state.constants.inverse
  refine ⟨unchanged.input.trans state.input, unchanged.output.trans state.output, unchanged.pool.trans state.table,
    unchanged.stack.trans state.stack, work, ⟨prime, inverse⟩, unchanged.running, ?_, ?_, ?_⟩
  · intro routine
    rw [memory]
    exact state.code routine
  · intro region isShared p inside
    rw [memory]
    exact state.shared _ isShared _ inside
  · intro p inside
    rw [memory]
    exact state.saved _ inside

theorem engine_field_call {base : BitVec 64} (c : Invocation base) (call : FieldCall) (s : State)
    (state : Engine c s) (selected : call ∈ fieldCalls) (start : s.pc = base + BitVec.ofNat 64 call.first)
    (left : (readLimbs s.mem (argumentAt s call.lhs)).value < PointLoad.prime)
    (right : (readLimbs s.mem (argumentAt s call.rhs)).value < PointLoad.prime) :
    ∃ value, let t := fieldRun call.operation (fieldEntered call s)
      LinkedExecution (imageAt base) s (fieldEvents call s) t ∧ CompletedFieldCall base call s t value ∧ Engine c t := by
  let t := fieldRun call.operation (fieldEntered call s)
  have grant := call_resources s state.work state.constants call selected start state.table right
  have leftBound : (readLimbs s.mem (argumentAt s call.lhs)).value < (readLimbs s.mem (s.readReg64 .x28)).value :=
    state.constants.prime.symm ▸ left
  have rightBound : (readLimbs s.mem (argumentAt s call.rhs)).value < (readLimbs s.mem (s.readReg64 .x28)).value :=
    state.constants.prime.symm ▸ right
  obtain ⟨value, trace, effect⟩ := field_call_replay call s selected start state.active (state.code .parent)
    (state.code (.arithmetic call.operation)) grant leftBound rightBound
  let target := destination c state call.output (call_fields_fit call selected).1
  have registers : EngineRegisters s t := ⟨effect.input, effect.output, effect.pool, effect.stack, effect.running⟩
  exact ⟨value, trace, effect, engine_after_write state target trace registers _ effect.memory⟩

end Crypto.P256.PointLoad.ARM64
