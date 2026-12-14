import Proofs.HKDFSHA256.ARM64ExpandInfo
import Proofs.HKDFSHA256.MemoryFrame

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (rangeEvents runRange Addr LinkedExecution routineAddress writeWords writeWords_word GrantsPreserved localBodies)
open EthLib.Cryptography.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 4700000

private theorem word_at_write (m : Arm64.Memory) (a v : Addr) :
    (m.write64 a v).read64 a = v := by
  simpa [writeWords] using (writeWords_word m a (fun _ => v) 1 0 (by decide) (by decide))

/-- Initialize the output byte list and the first block's public registers.
The key and the initial caller metadata have already been established. -/
theorem ExpandLocalMemory.seed_loop {base s b prk info length ready code}
    (c : ExpandLocalMemory base s b prk info length code)
    (room : ExpandRoom b info length) (grants : GrantsPreserved s.mem ready.mem)
    (loaded : (expandProgram base).CodeLoaded ready.mem)
    (state : ExpandInfoResult base b s ready prk info length) :
    ∃ out obs, ProfileExpandLocal base ready obs out ∧ obs.length = 12 ∧
      LoopInvariant base b s out prk info length 0 ∧
      obs = rangeEvents expand 0xb8 6 ready ++ rangeEvents expand 0xd0 6 (seedHeader ready) ∧
      runRange expand 0xb8 6 ready = some (seedHeader ready) := by
  let capacity := b.scratch.bytes
  let outputFirst := regionSlice b.output 8 8
  let outputSecond := regionSlice b.output 16 8
  let seedScratch := regionSlice b.scratch 8 8
  let infoRegion := regionSlice b.scratch 128 info.bytes.size
  let withOffset := ready.mem.write64 (b.output.base + 8#64) 24#64
  let withCount := withOffset.write64 (b.output.base + 16#64) (BitVec.ofNat 64 length)
  let withScratch := withCount.write64 (b.scratch.base + 8#64) (BitVec.ofNat 64 (capacity - 8))
  let tooled := seedHeader ready
  let out := seedState tooled
  have scratchSize : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have outputSize : 24 + length ≤ b.output.bytes := room.output
  have infoWithin (p : Addr) (h : infoRegion.Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p h
  have scratchFirstHeader (p : Addr) (yes : (regionSlice b.scratch 0 8).Contains p) :
      ¬ infoRegion.Contains p :=
    fun hit => regionSlices_disjoint _ _ _ _ _ c.valid.scratch (by decide : 0 + 8 ≤ 128) (by omega) p ⟨yes, hit⟩
  have initialFrame : MemoryFrame (fun p => b.stack.Contains p ∨ infoRegion.Contains p) s.mem ready.mem :=
    fun p off => state.frame p (fun h => off (.inl h)) (fun h => off (.inr h))
  have capAt : ready.mem.read64 b.scratch.base = BitVec.ofNat 64 capacity := by
    have capRegion : (regionSlice b.scratch 0 8).Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
    have kept := initialFrame.read_word (regionSlice b.scratch 0 8) capRegion (fun p inside hit => by
      cases hit with
      | inl stack => exact c.valid.stackScratch p ⟨stack, regionSlice_inside _ _ _ c.valid.scratch (by omega) p inside⟩
      | inr payload => exact scratchFirstHeader p inside payload) 0 (by change 8 ≤ 8; decide)
    rw [show ready.mem.read64 b.scratch.base = s.mem.read64 b.scratch.base from
      by simpa [regionSlice] using kept]
    exact c.data.scratchBytes
  have outAt : ready.mem.read64 b.output.base = BitVec.ofNat 64 b.output.bytes := by
    have kept := initialFrame.read_word b.output c.valid.output (fun p present hit => by
      cases hit with
      | inl stack => exact c.valid.stackOutput p ⟨stack, present⟩
      | inr payload => exact c.valid.scratchOutput p ⟨infoWithin p payload, present⟩) 0 (by omega)
    rw [show ready.mem.read64 b.output.base = _ from by simpa using kept]
    exact c.data.outputBytes
  have firstValid : outputFirst.Valid := regionSlice_valid _ _ _ c.valid.output (by omega)
  have secondValid : outputSecond.Valid := regionSlice_valid _ _ _ c.valid.output (by omega)
  have seedValid : seedScratch.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have f1 : MemoryFrame outputFirst.Contains ready.mem withOffset := by
    have h := word_write_frame ready.mem outputFirst 0 24#64 firstValid (by change 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using h
  have f2 : MemoryFrame outputSecond.Contains withOffset withCount := by
    have h := word_write_frame withOffset outputSecond 0 (BitVec.ofNat 64 length) secondValid (by change 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using h
  have f3 : MemoryFrame seedScratch.Contains withCount withScratch := by
    have h := word_write_frame withCount seedScratch 0 (BitVec.ofNat 64 (capacity - 8)) seedValid (by change 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using h
  have endWrites : MemoryFrame (fun p => (outputFirst.Contains p ∨ outputSecond.Contains p) ∨ seedScratch.Contains p)
      ready.mem withScratch := (f1.append f2).append f3
  have firstInside (p : Addr) : outputFirst.Contains p → b.output.Contains p :=
    regionSlice_inside _ _ _ c.valid.output (by omega) p
  have secondInside (p : Addr) : outputSecond.Contains p → b.output.Contains p :=
    regionSlice_inside _ _ _ c.valid.output (by omega) p
  have seedInside (p : Addr) : seedScratch.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have stackOff (p : Addr) (onStack : b.stack.Contains p) :
      ¬ ((outputFirst.Contains p ∨ outputSecond.Contains p) ∨ seedScratch.Contains p) := by
    rintro ((f | g) | h)
    · exact c.valid.stackOutput p ⟨onStack, firstInside p f⟩
    · exact c.valid.stackOutput p ⟨onStack, secondInside p g⟩
    · exact c.valid.stackScratch p ⟨onStack, seedInside p h⟩
  have capIsolated : withCount.read64 b.scratch.base = ready.mem.read64 b.scratch.base := by
    have kept := (f1.append f2).read_word b.scratch c.valid.scratch (fun p hit => by
      rintro (first | second)
      · exact c.valid.scratchOutput p ⟨hit, firstInside p first⟩
      · exact c.valid.scratchOutput p ⟨hit, secondInside p second⟩) 0 (by omega)
    simpa only [BitVec.add_zero] using kept
  have sub : ready.mem.read64 b.scratch.base - 8#64 = BitVec.ofNat 64 (capacity - 8) := by
    rw [capAt, BitVec.ofNat_sub_ofNat_of_le capacity 8 (by decide) c.data.scratchMin]
  have memory : out.mem = withScratch := by
    change (seedHeader ready).mem = _
    simp only [seedHeader, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.writeReg64, Arm64.Reg.x9,
      state.params.scratch, state.params.output, state.params.length, sub]
    rfl
  have read : ready.mem.canRead (ready.readReg64 .x21) 8 = true := by
    rw [state.params.scratch]
    have got := caller_region_read _ b.scratch c.valid.scratch c.scratchRead 0 8 (by omega)
    exact grants.read _ _ (by simpa only [BitVec.add_zero] using got)
  have writeOutput (off : Nat) (fit : off + 8 ≤ b.output.bytes) :
      ready.mem.canWrite (ready.readReg64 .x22 + BitVec.ofNat 64 off) 8 = true := by
    rw [state.params.output, grants.write]
    exact caller_region_write _ b.output c.valid.output c.outputWrite off 8 fit
  have writeInner : ready.mem.canWrite (ready.readReg64 .x21 + 8#64) 8 = true := by
    rw [state.params.scratch, grants.write]
    exact caller_region_write _ b.scratch c.valid.scratch c.scratchWrite 8 8 (by omega)
  have keptHeader : ((ready.mem.write64 (ready.readReg64 .x22 + 8#64) 24#64).write64
      (ready.readReg64 .x22 + 16#64) (ready.readReg64 .x23)).read64 (ready.readReg64 .x21) =
      ready.mem.read64 (ready.readReg64 .x21) := by
    rw [state.params.scratch, state.params.output, state.params.length]
    exact capIsolated
  have header := profile_expand_range state.pc (by decide) loaded
    (by decide +kernel) (expand_seed_header ready read (writeOutput 8 (by omega))
      (writeOutput 16 (by omega)) writeInner keptHeader) state.live
  have headerPC : tooled.pc = routineAddress base expand + 0xd0#64 := by
    change ready.pc + 24#64 = _
    rw [state.pc, BitVec.add_assoc]
    rfl
  have initialized := profile_expand_range headerPC (by decide) (header.1.keeps_code loaded)
    (by decide +kernel) (expand_seed_registers tooled) state.live
  have outPC : out.pc = routineAddress base expand + 0xe8#64 := by
    change tooled.pc + 24#64 = _
    rw [headerPC, BitVec.add_assoc]
    rfl
  refine ⟨out, _, header.1.append initialized.1, ?_, ⟨outPC, state.sp, state.live,
    ⟨state.params.prk, state.params.info, state.params.scratch, state.params.output, state.params.length⟩,
    rfl, state.count, rfl, congrArg (· + 24#64) state.params.output, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, expand_seed_header ready read (writeOutput 8 (by omega)) (writeOutput 16 (by omega)) writeInner keptHeader⟩
  · rw [List.length_append, header.2, initialized.2]
  · intro i
    rw [memory, endWrites.read8]
    · exact state.infoAt i
    · have hit := caller_region_contains_offset _ c.valid.scratch (128 + i.val) (by have := i.isLt; omega)
      have belongs : b.scratch.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hit
      rintro ((a | b') | h)
      · exact c.valid.scratchOutput _ ⟨belongs, firstInside _ a⟩
      · exact c.valid.scratchOutput _ ⟨belongs, secondInside _ b'⟩
      · have copy := caller_region_contains_offset infoRegion (regionSlice_valid _ _ _ c.valid.scratch (by omega)) i.val i.isLt
        exact regionSlices_disjoint _ _ _ _ _ c.valid.scratch (by decide : 8 + 8 ≤ 128) (by omega) _ ⟨h, copy⟩
  · intro i
    rw [memory, endWrites.read8]
    · exact state.block i
    · apply stackOff
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.local_contains (96 + i.val) (by have := i.isLt; omega)
  · intro i
    have h := i.isLt
    change i.val < 0 at h
    omega
  · rw [memory]
    exact word_at_write _ _ _
  · rw [memory]
    have unchanged := endWrites.read_word (regionSlice b.output 0 8) (regionSlice_valid _ _ _ c.valid.output (by omega))
      (fun p on => by
        rintro ((first | second) | scratch)
        · exact regionSlices_disjoint _ _ _ _ _ c.valid.output (by decide : 0 + 8 ≤ 8) (by omega) p ⟨on, first⟩
        · exact regionSlices_disjoint _ _ _ _ _ c.valid.output (by decide : 0 + 8 ≤ 16) (by omega) p ⟨on, second⟩
        · exact c.valid.scratchOutput p ⟨seedInside p scratch, regionSlice_inside _ _ _ c.valid.output (by omega) p on⟩)
      0 (by change 8 ≤ 8; decide)
    have same : withScratch.read64 b.output.base = ready.mem.read64 b.output.base := by
      simpa only [regionSlice, BitVec.add_zero] using unchanged
    exact same.trans outAt
  · rw [memory]
    have off (p : Addr) (on : outputFirst.Contains p) :
        ¬ (outputSecond.Contains p ∨ seedScratch.Contains p) := by
      rintro (following | scratch)
      · exact regionSlices_disjoint _ _ _ _ _ c.valid.output
          (by decide : 8 + 8 ≤ 16) (by omega) p ⟨on, following⟩
      · exact c.valid.scratchOutput p ⟨seedInside p scratch, firstInside p on⟩
    have kept := (f2.append f3).read_word outputFirst firstValid off 0 (by change 8 ≤ 8; decide)
    have same : withScratch.read64 (b.output.base + 8#64) = withOffset.read64 (b.output.base + 8#64) := by
      simpa only [outputFirst, regionSlice, BitVec.add_zero] using kept
    exact same.trans (word_at_write _ _ _)
  · rw [memory]
    have kept := f3.read_word outputSecond secondValid (fun p on hit =>
      c.valid.scratchOutput p ⟨seedInside p hit, secondInside p on⟩) 0 (by change 8 ≤ 8; decide)
    have same : withScratch.read64 (b.output.base + 16#64) = withCount.read64 (b.output.base + 16#64) := by
      simpa only [outputSecond, regionSlice, BitVec.add_zero] using kept
    exact same.trans (word_at_write _ _ _)
  · intro i
    have h := i.isLt
    simp only [hkdfPrefix_size, Nat.mul_zero, Nat.min_zero] at h
    omega
  · intro p holds
    rw [memory, endWrites p (stackOff p (c.saved_inside p holds))]
    exact state.spills p holds
  · intro p stackOff scratchOff outputOff
    rw [memory]
    apply Eq.trans (endWrites p _) (state.frame p stackOff _)
    · rintro ((first | second) | scratch)
      · exact outputOff (regionSlice_subset _ 8 8 8 (16 + length) c.valid.output (by decide) (by omega) (by omega) p first)
      · exact outputOff (regionSlice_subset _ 16 8 8 (16 + length) c.valid.output (by decide) (by omega) (by omega) p second)
      · exact scratchOff (regionSlice_subset _ 8 8 8 (121 + info.bytes.size) c.valid.scratch
          (by decide) (by omega) (by omega) p scratch)
    · intro payload
      exact scratchOff (regionSlice_subset _ 128 info.bytes.size 8 (121 + info.bytes.size) c.valid.scratch
        (by decide) (by omega) (by omega) p payload)

  · intro i impossible
    omega
  · intro _ p stackOff sizeOff infoOff outputOff
    rw [memory]
    apply Eq.trans (endWrites p _) (state.frame p stackOff infoOff)
    rintro ((first | second) | scratch)
    · exact outputOff (regionSlice_subset _ 8 8 8 (16 + length) c.valid.output (by decide) (by omega) (by omega) p first)
    · exact outputOff (regionSlice_subset _ 16 8 8 (16 + length) c.valid.output (by decide) (by omega) (by omega) p second)
    · exact sizeOff scratch

theorem ExpandCall.seed_loop {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (room : ExpandRoom b info length) (prior : LinkedExecution base s events ready)
    (state : ExpandInfoResult base b s ready prk info length) :
    ∃ out obs, LinkedExecution base ready obs out ∧ obs.length = 12 ∧
      LoopInvariant base b s out prk info length 0 ∧
      obs = rangeEvents expand 0xb8 6 ready ++ rangeEvents expand 0xd0 6 (seedHeader ready) ∧
      runRange expand 0xb8 6 ready = some (seedHeader ready) := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.seed_loop room prior.grants (prior.keeps_code _ c.executable) state
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
