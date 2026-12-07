import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

private theorem frame_readable (s : State) (region : Region) (grant : Readable s.mem region) :
    Readable (frameMem s 96#64) region :=
  ⟨grant.valid, fun _ hit => writeWords_canRead _ _ _ _ _ _ (grant.read _ hit)⟩

private theorem frame_writable (s : State) (region : Region) (grant : Writable s.mem region) :
    Writable (frameMem s 96#64) region :=
  ⟨grant.valid, fun _ hit => (writeWords_canWrite _ _ _ _ _ _).trans (grant.write _ hit)⟩

private theorem readable_slice {memory : Arm64.Memory} {region : Region}
    (grants : Readable memory region) {offset bytes : Nat} (fits : offset + bytes ≤ region.bytes) :
    Readable memory (regionSlice region offset bytes) :=
  ⟨regionSlice_valid _ _ _ grants.valid fits, fun p part => grants.read p (regionSlice_inside _ _ _ grants.valid fits p part)⟩

private theorem writable_slice {memory : Arm64.Memory} {region : Region}
    (grants : Writable memory region) {offset bytes : Nat} (fits : offset + bytes ≤ region.bytes) :
    Writable memory (regionSlice region offset bytes) :=
  ⟨regionSlice_valid _ _ _ grants.valid fits, fun p part => grants.write p (regionSlice_inside _ _ _ grants.valid fits p part)⟩

abbrev validTag (s : State) : Prop := s.mem.read8 (s.readReg64 .x0) = 4#8

structure Started {base : BitVec 64} (c : Invocation base) (s : State) : Prop where
  input : s.readReg64 .x20 = (inputAt c.cpu).base
  output : s.readReg64 .x19 = (outputAt c.cpu).base
  pool : s.readReg64 .x28 = (tableAt base).base
  code : s.readReg64 .x0 = 5#64
  pc : s.pc = base + if validTag c.cpu then 60#64 else 468#64
  stack : s.sp = (stackAt c.cpu).base
  memory : s.mem = frameMem c.cpu 96#64
  work : WorkingMemory s
  running : s.status = .Running

theorem started {base : BitVec 64} (c : Invocation base) : Started c (tagDispatch c.cpu) := by
  let s := tagDispatch c.cpu
  have view := tag_prefix_effect c.cpu (invocation_entry c)
  have data : s.mem = frameMem c.cpu 96#64 := view.memory
  have stack : s.sp = (stackAt c.cpu).base := view.stack
  have key : s.readReg64 .x20 = (inputAt c.cpu).base := view.input
  have output : s.readReg64 .x19 = (outputAt c.cpu).base := view.output
  have table : s.readReg64 .x28 = (tableAt base).base := by
    rw [view.modulus, c.entry]
    rfl
  have localRegion : localsRegion s = regionSlice (stackAt c.cpu) 0 128 := by
    simp [localsRegion, regionSlice, stack]
  have outRegion : resultRegion s = outputAt c.cpu := by simp [resultRegion, output, outputAt]
  have constantsRegion : poolRegion s = tableAt base := by simp [poolRegion, table, tableAt]
  have memory : WorkingMemory s := by
    constructor
    · rw [data, localRegion]
      exact readable_slice (frame_readable _ _ c.localReads) (by change 0 + 128 ≤ 224; decide)
    · rw [data, localRegion]
      exact writable_slice (frame_writable _ _ c.localWrites) (by change 0 + 128 ≤ 224; decide)
    · rw [data, outRegion]
      exact frame_readable _ _ c.targetReads
    · rw [data, outRegion]
      exact frame_writable _ _ c.targets
    · rw [data, constantsRegion]
      exact frame_readable _ _ c.constants
  have tag : (frameMem c.cpu 96#64).read8 (c.cpu.readReg64 .x0) = c.cpu.mem.read8 (c.cpu.readReg64 .x0) :=
    tag_preserved c.cpu (invocation_tag_memory c)
  refine ⟨key, output, table, view.statusCode, ?_, stack, data, memory, view.running.trans c.live⟩
  rw [view.pc, c.entry, tag]

private theorem coordinate_access_at {base : BitVec 64} (c : Invocation base) (s : State)
    (tracks : Started c s) (offset : Nat) (fits : offset + 32 ≤ 65) :
    Crypto.P256.ModAdd.ARM64.ReadBlock s.mem (s.readReg64 .x20 + BitVec.ofNat 64 offset) := by
  have bytes (i : Nat) (span : i + 8 ≤ 32) := caller_region_read _ _ c.input.valid c.input.read (offset + i) 8
    (by change offset + i + 8 ≤ 65; omega)
  rw [tracks.memory, tracks.input]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact writeWords_canRead _ _ _ _ _ _ (by simpa using bytes 0 (by decide))
  · exact writeWords_canRead _ _ _ _ _ _ (by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using bytes 8 (by decide))
  · exact writeWords_canRead _ _ _ _ _ _ (by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using bytes 16 (by decide))
  · exact writeWords_canRead _ _ _ _ _ _ (by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using bytes 24 (by decide))

theorem x_grants {base : BitVec 64} (c : Invocation base) : coordinateGrants (tagDispatch c.cpu) 1 := by
  have block := coordinate_access_at c _ (started c) 1 (by decide)
  exact ⟨block.first, block.second, block.third, block.fourth⟩

theorem started_preserves_shared {base : BitVec 64} (c : Invocation base) {region : Region}
    (shared : region ∈ protectedInputs base c.cpu) {s : State} (begin : Started c s) :
    ∀ p, region.Contains p → s.mem.cells p = c.cpu.mem.cells p := by
  intro p within
  have savedRegionPart : savedRegion c.cpu = regionSlice (stackAt c.cpu) 128 96 := by
    rw [stackAt, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have savedValid : (savedRegion c.cpu).Valid := (invocation_tag_memory c).savesValid
  have outside : ¬ (savedRegion c.cpu).Contains p := by
    intro hit
    rw [savedRegionPart] at hit
    have stack := regionSlice_inside _ 128 96 c.localReads.valid (by change 128 + 96 ≤ 224; decide) p hit
    exact c.stackShared _ shared p ⟨stack, within⟩
  rw [begin.memory]
  exact writeWords_outside _ _ _ 12 _ (caller_outside_delta _ savedValid p outside)

theorem started_constants {base : BitVec 64} (c : Invocation base) {s : State} (begin : Started c s) :
    FieldConstants s := by
  have same := started_preserves_shared c (region := tableAt base) (by simp [protectedInputs]) begin
  have prime : readLimbs s.mem (s.readReg64 .x28) = primeWords := by
    rw [begin.pool]
    have eq := read_limbs_on c.constants.valid same 0 (by change 0 + 32 ≤ 304; decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, c.prime] using eq
  have inverse : s.mem.read64 (s.readReg64 .x28 + 32#64) = 1#64 := by
    rw [begin.pool]
    have eq := read_word_on c.constants.valid same 32 (by change 32 + 8 ≤ 304; decide)
    simpa only [BitVec.ofNat_eq_ofNat, c.inverse] using eq
  refine ⟨?_, ?_⟩
  · change (readLimbs s.mem (s.readReg64 .x28)).value = _
    rw [prime, prime_words_value]
  · rw [inverse]
    rfl

end Crypto.P256.PointLoad.ARM64
