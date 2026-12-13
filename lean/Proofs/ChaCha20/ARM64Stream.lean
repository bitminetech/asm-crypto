import Proofs.ChaCha20.ARM64XorProgress

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

structure StreamEntry (s : Arm64.State) : Prop where
  block : IterationBlockEntry s
  source : ∀ i n, i + n ≤ remainingBytes s → s.mem.canRead (atByte (sourceBase s) i) n = true
  target : ∀ i n, i + n ≤ remainingBytes s → s.mem.canWrite (atByte (targetBase s) i) n = true
  scratch : ∀ i n, i + n ≤ 64 → s.mem.canRead (atByte s.sp i) n = true
  inputOutput : ∀ i < remainingBytes s, ∀ j < remainingBytes s,
    atByte (sourceBase s) i ≠ atByte (targetBase s) j
  workspaceOutput : ∀ i < 68, ∀ j < remainingBytes s, atByte s.sp i ≠ atByte (targetBase s) j
  frameOutput : ∀ i < 32, ∀ j < remainingBytes s, atByte (frameBase s) i ≠ atByte (targetBase s) j
  sourceWorkspace : ∀ i < remainingBytes s,
    32 ≤ (atByte (sourceBase s) i - frameBase s).toNat ∧ 68 ≤ (atByte (sourceBase s) i - s.sp).toNat
  keyWorkspace : ∀ i < 32, 68 ≤ (atByte (streamKey s) i - s.sp).toNat
  nonceWorkspace : ∀ i < 12, 68 ≤ (atByte (streamNonce s) i - s.sp).toNat
  keyOutput : ∀ i < 32, ∀ j < remainingBytes s, atByte (streamKey s) i ≠ atByte (targetBase s) j
  nonceOutput : ∀ i < 12, ∀ j < remainingBytes s, atByte (streamNonce s) i ≠ atByte (targetBase s) j

theorem StreamEntry.iteration {s : Arm64.State} (entry : StreamEntry s) (h : 0 < remainingBytes s) :
    IterationEntry s := by
  have shorter : sourceLength s ≤ remainingBytes s := Nat.min_le_right _ _
  refine ⟨entry.block, h, ?_, ?_, entry.scratch, ?_, ?_, ?_⟩
  · exact fun i n fit => entry.source i n (fit.trans shorter)
  · exact fun i n fit => entry.target i n (fit.trans shorter)
  · exact fun i hi j hj => entry.inputOutput i (hi.trans_le shorter) j (hj.trans_le shorter)
  · exact fun i hi j hj => entry.workspaceOutput i ((hi.trans_le (Nat.min_le_left _ _)).trans (by decide : 64 < 68)) j (hj.trans_le shorter)
  · exact fun i hi => entry.sourceWorkspace i (hi.trans_le shorter)

theorem guard_pc (s : Arm64.State) (pc : Address) (entry : StreamEntry s) :
    StreamEntry (s.setPC pc) := by
  have block := entry.block
  exact ⟨⟨block.live, block.aligned, block.stackRead, block.stackWrite, block.keyRead, block.nonceRead,
    block.keySeparate, block.nonceSeparate, block.counterRead, block.counterWrite,
    block.keyScratch, block.nonceScratch, block.streamWrite⟩,
    entry.source, entry.target, entry.scratch, entry.inputOutput, entry.workspaceOutput, entry.frameOutput,
    entry.sourceWorkspace, entry.keyWorkspace, entry.nonceWorkspace, entry.keyOutput, entry.nonceOutput⟩

private theorem distance_of_disjoint (p base : Address) (count : Nat)
    (apart : ∀ j < count, p ≠ atByte base j) : count ≤ (p - base).toNat := by
  by_contra! near
  exact apart _ near (address_reconstruct base p).symm

private theorem source_after {s t : Arm64.State} (h : IterationResult s t) :
    sourceBase t = sourceBase s :=
  (xorNV_source h.saves).trans (increment_source s)

private theorem target_after {s t : Arm64.State} (h : IterationResult s t) :
    targetBase t = targetBase s :=
  (xorNV_target h.saves).trans (increment_target s)

private theorem count_after {s t : Arm64.State} (h : IterationResult s t) :
    remainingBytes t = remainingBytes s :=
  (xorNV_count h.saves).trans (increment_count s)

private theorem key_after {s t : Arm64.State} (h : IterationResult s t) :
    streamKey t = streamKey s := by
  trans (incrementCounterState s).readReg64 .x19
  · exact xorNV_read h.saves 1
  · simp (config := { decide := true }) [incrementCounterState, streamKey,
      Arm64.State.writeReg32, Arm64.Reg.x19, Arm64.Reg.x21]

private theorem nonce_after {s t : Arm64.State} (h : IterationResult s t) :
    streamNonce t = streamNonce s := by
  trans (incrementCounterState s).readReg64 .x20
  · exact xorNV_read h.saves 2
  · simp (config := { decide := true }) [incrementCounterState, streamNonce,
      Arm64.State.writeReg32, Arm64.Reg.x20, Arm64.Reg.x21]

private theorem read_stream_key {s t : Arm64.State} (entry : StreamEntry s) (h : IterationResult s t) :
    readBytes t.mem (streamKey s) 32 = readBytes s.mem (streamKey s) 32 := by
  apply Vector.ext
  intro i hi
  have same := h.exterior (atByte (streamKey s) i) (entry.block.keySeparate i hi) (entry.keyWorkspace i hi)
    (distance_of_disjoint _ _ _ fun j hj => entry.keyOutput i hi j (hj.trans_le (Nat.min_le_right _ _)))
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, atByte] at same ⊢
  rw [same]

private theorem read_stream_nonce {s t : Arm64.State} (entry : StreamEntry s) (h : IterationResult s t) :
    readBytes t.mem (streamNonce s) 12 = readBytes s.mem (streamNonce s) 12 := by
  apply Vector.ext
  intro i hi
  have same := h.exterior (atByte (streamNonce s) i) (entry.block.nonceSeparate i hi) (entry.nonceWorkspace i hi)
    (distance_of_disjoint _ _ _ fun j hj => entry.nonceOutput i hi j (hj.trans_le (Nat.min_le_right _ _)))
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, atByte] at same ⊢
  rw [same]

private theorem frame_sp {s t : Arm64.State} (eq : s.sp = t.sp) : frameBase s = frameBase t :=
  congrArg (· - 32#64) eq

structure NextChunk (s next : Arm64.State) : Prop where
  mem : next.mem = (runIteration s).mem
  stack : next.sp = s.sp
  live : next.status = s.status
  source : sourceBase next = atByte (sourceBase s) 64
  target : targetBase next = atByte (targetBase s) 64
  count : remainingBytes next = remainingBytes s - 64
  key : streamKey next = streamKey s
  nonce : streamNonce next = streamNonce s
  counter : streamCounter next = streamCounter s + 1
  pc : next.pc = s.pc - 4#64

theorem next_chunk (s : Arm64.State) (full : 64 ≤ remainingBytes s) (entry : StreamEntry s) :
    NextChunk s (runDecoded backToInputGuard (runIteration s)) := by
  let work := runIteration s
  have effect : IterationResult s work := iteration_effect s (entry.iteration (by omega))
  rw [advance_effect]
  have next := advance_chunk work (by rwa [count_after effect])
  refine ⟨next.1, next.2.1.trans effect.stack, next.2.2.1.trans effect.status, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact next.2.2.2.1.trans (by rw [source_after effect]; rfl)
  · exact next.2.2.2.2.1.trans (by rw [target_after effect]; rfl)
  · exact next.2.2.2.2.2.1.trans (by rw [count_after effect])
  · exact next.2.2.2.2.2.2.1.trans (key_after effect)
  · exact next.2.2.2.2.2.2.2.1.trans (nonce_after effect)
  · exact next.2.2.2.2.2.2.2.2.trans ((xorNV_counter effect.saves).trans (increment_counter s))
  · change work.pc - 72#64 = _
    rw [effect.pc, if_pos full]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem StreamEntry.advance {s next : Arm64.State}
    (entry : StreamEntry s) (h : NextChunk s next) (full : 64 ≤ remainingBytes s)
    (effect : IterationResult s (runIteration s)) :
    StreamEntry next := by
  have block := entry.block
  have frame := frame_sp h.stack
  have count := h.count
  have readable (a : Address) (n : Nat) (value : s.mem.canRead a n = true) :
      next.mem.canRead a n = true := by rw [h.mem]; exact effect.readable a n value
  have writable (a : Address) (n : Nat) : next.mem.canWrite a n = s.mem.canWrite a n := by
    rw [h.mem, effect.writable]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h.live.trans block.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Arm64.State.spAligned, h.stack] using block.aligned
    · intro i hi
      rw [frame]
      exact readable _ _ (block.stackRead i hi)
    · intro i hi
      rw [frame, writable]
      exact block.stackWrite i hi
    · intro i hi
      rw [h.key]
      exact readable _ _ (block.keyRead i hi)
    · intro i hi
      rw [h.nonce]
      exact readable _ _ (block.nonceRead i hi)
    · simpa only [h.key, frame] using block.keySeparate
    · simpa only [h.nonce, frame] using block.nonceSeparate
    · rw [h.stack]
      exact readable _ _ block.counterRead
    · rw [h.stack, writable]
      exact block.counterWrite
    · simpa only [h.key, h.stack] using block.keyScratch
    · simpa only [h.nonce, h.stack] using block.nonceScratch
    · simpa only [h.stack, writable] using block.streamWrite
  · intro i n inside
    rw [h.source, atByte_add]
    apply readable
    exact entry.source _ _ (by rw [count] at inside; omega)
  · intro i n inside
    rw [h.target, atByte_add, writable]
    exact entry.target _ _ (by rw [count] at inside; omega)
  · intro i n inside
    rw [h.stack]
    exact readable _ _ (entry.scratch i n inside)
  · intro i hi j hj
    rw [h.source, h.target, atByte_add, atByte_add]
    exact entry.inputOutput _ (by rw [count] at hi; omega) _ (by rw [count] at hj; omega)
  · intro i hi j hj
    rw [h.stack, h.target, atByte_add]
    exact entry.workspaceOutput i hi _ (by rw [count] at hj; omega)
  · intro i hi j hj
    rw [frame, h.target, atByte_add]
    exact entry.frameOutput i hi _ (by rw [count] at hj; omega)
  · intro i hi
    rw [h.source, h.stack, frame, atByte_add]
    exact entry.sourceWorkspace _ (by rw [count] at hi; omega)
  · simpa only [h.key, h.stack] using entry.keyWorkspace
  · simpa only [h.nonce, h.stack] using entry.nonceWorkspace
  · intro i hi j hj
    rw [h.key, h.target, atByte_add]
    exact entry.keyOutput i hi _ (by rw [count] at hj; omega)
  · intro i hi j hj
    rw [h.nonce, h.target, atByte_add]
    exact entry.nonceOutput i hi _ (by rw [count] at hj; omega)

private theorem outside_shifted {addr base : Address} {n : Nat}
    (range : 64 ≤ n) (away : n ≤ (addr - base).toNat) :
    n - 64 ≤ (addr - atByte base 64).toNat := by
  have diff : addr - atByte base 64 = addr - base - 64#64 := by
    change addr - (base + 64#64) = addr - base - 64#64
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [diff, BitVec.toNat_sub]
  have bound := (addr - base).isLt
  change n - 64 ≤ (2 ^ 64 - 64 + (addr - base).toNat) % 2 ^ 64
  have sum : 2 ^ 64 - 64 + (addr - base).toNat =
      ((addr - base).toNat - 64) + 2 ^ 64 := by omega
  rw [sum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem previous_byte {base : Address} {n i : Nat}
    (len : n < 2 ^ 64) (inside : i < 64) :
    n - 64 ≤ (atByte base i - atByte base 64).toNat := by
  simp only [atByte, bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  change n - 64 ≤ (2 ^ 64 - 64 + i) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem increment_index (ctr : UInt32) (i : Nat) :
    ctr + 1 + UInt32.ofNat i = ctr + UInt32.ofNat (i + 1) := by
  rw [UInt32.ofNat_add]
  simp [UInt32.add_assoc, UInt32.add_comm]

structure StreamResult (s out : Arm64.State) : Prop where
  bytes : ∀ i, ∀ within : i < remainingBytes s,
    out.mem.read8 (atByte (targetBase s) i) = s.mem.read8 (atByte (sourceBase s) i) ^^^
      ((Crypto.Reference.chacha20Block (readBytes s.mem (streamKey s) 32)
        (streamCounter s + UInt32.ofNat (i / 64)) (readBytes s.mem (streamNonce s) 12))[i % 64]'(by omega)).toBitVec
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + 120#64
  exterior : ∀ a, 32 ≤ (a - frameBase s).toNat → 68 ≤ (a - s.sp).toNat →
    remainingBytes s ≤ (a - targetBase s).toNat → out.mem.cells a = s.mem.cells a
  readable : ∀ a n, s.mem.canRead a n = true → out.mem.canRead a n = true

attribute [local irreducible] runIteration runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem stream_body (fuel : Nat) (s : Arm64.State)
    (count : fuel = (remainingBytes s + 63) / 64) (entry : StreamEntry s) :
    StreamResult s (runChunks fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have empty : remainingBytes s = 0 := by omega
    rw [runChunks, guard_effect, if_pos empty]
    refine ⟨?_, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ h => h⟩
    intro i hi
    omega
  | succ fuel ih =>
    let guarded := runDecoded inputGuard s
    have nonempty : 0 < remainingBytes s := by omega
    have guard : guarded = s.setPC (s.pc + 4#64) := by
      rw [show guarded = runDecoded inputGuard s from rfl, guard_effect, if_neg (by omega)]
    let done := runIteration guarded
    have shape : remainingBytes guarded = remainingBytes s ∧ guarded.sp = s.sp ∧
        guarded.status = s.status ∧ guarded.mem = s.mem ∧ guarded.pc = s.pc + 4#64 ∧
        sourceBase guarded = sourceBase s ∧ targetBase guarded = targetBase s ∧
        streamKey guarded = streamKey s ∧ streamNonce guarded = streamNonce s ∧
        streamCounter guarded = streamCounter s := by
      rw [guard]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨size, sp, status, mem, pc, source, target, key, nonce, ctr⟩ := shape
    have scope : StreamEntry guarded := by rw [guard]; exact guard_pc _ _ entry
    have work : IterationResult guarded done := iteration_effect guarded (scope.iteration (by omega))
    have width : sourceLength guarded = min 64 (remainingBytes s) := by rw [sourceLength, size]
    have finished : StreamResult s (runChunks (fuel + 1) s) := by
      change StreamResult s (if 64 ≤ remainingBytes s then
        runChunks fuel (runDecoded backToInputGuard done) else done)
      by_cases full : 64 ≤ remainingBytes s
      · rw [if_pos full]
        let next := runDecoded backToInputGuard done
        have step : NextChunk guarded next := next_chunk guarded (by omega) scope
        have nextEntry := scope.advance step (by omega) work
        have shorter : fuel = (remainingBytes next + 63) / 64 := by rw [step.count, size]; omega
        have tail := ih next shorter nextEntry
        have chunk : sourceLength guarded = 64 := by rw [width, Nat.min_eq_left full]
        have frameNext := frame_sp (step.stack.trans sp)
        have frameGuard := frame_sp sp
        have readsKey : readBytes next.mem (streamKey next) 32 = readBytes s.mem (streamKey s) 32 := by
          rw [step.key, step.mem, read_stream_key scope work, mem, key]
        have readsNonce : readBytes next.mem (streamNonce next) 12 = readBytes s.mem (streamNonce s) 12 := by
          rw [step.nonce, step.mem, read_stream_nonce scope work, mem, nonce]
        have nextTarget : targetBase next = atByte (targetBase s) 64 := step.target.trans (by rw [target])
        have nextSource : sourceBase next = atByte (sourceBase s) 64 := step.source.trans (by rw [source])
        refine ⟨?_, tail.stack.trans (step.stack.trans sp), tail.status.trans (step.live.trans status),
          ?_, ?_, fun a n h => tail.readable a n (by rw [step.mem]; exact work.readable _ _ (by rwa [mem]))⟩
        · intro i inside
          by_cases leading : i < 64
          · have keep := tail.exterior (atByte (targetBase s) i) ?_ ?_ ?_
            · have formula := work.output i (by rwa [chunk])
              rw [target, source, mem, key, nonce, ctr] at formula
              rw [read8_of_cell _ keep, step.mem, formula]
              have low : i / 64 = 0 := Nat.div_eq_of_lt leading
              have offset : i % 64 = i := Nat.mod_eq_of_lt leading
              simp only [low, offset, show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero]
            · rw [frameNext]
              exact distance_of_disjoint _ _ _ fun j hj => (entry.frameOutput j hj i inside).symm
            · rw [step.stack, sp]
              exact distance_of_disjoint _ _ _ fun j hj => (entry.workspaceOutput j hj i inside).symm
            · rw [step.count, size, nextTarget]
              exact previous_byte (by exact (s.readReg64 .x24).isLt) leading
          · let j := i - 64
            have hi : j < remainingBytes next := by rw [step.count, size]; omega
            have indexes : 64 + j = i := by omega
            have div : j / 64 + 1 = i / 64 := by dsimp [j]; omega
            have mod : j % 64 = i % 64 := by dsimp [j]; omega
            have formula := tail.bytes j hi
            rw [nextTarget, nextSource, atByte_add, atByte_add, indexes, readsKey, readsNonce,
              step.counter, ctr, increment_index, div] at formula
            have safe := entry.sourceWorkspace i inside
            have noTarget : sourceLength guarded ≤ (atByte (sourceBase s) i - targetBase guarded).toNat := by
              rw [target, chunk]
              exact distance_of_disjoint _ _ _ fun k hk =>
                entry.inputOutput i inside k (hk.trans_le full)
            have old := work.exterior _ (by rw [frameGuard]; exact safe.1)
              (by rw [sp]; exact safe.2) noTarget
            rw [step.mem, read8_of_cell _ old, mem] at formula
            simpa only [mod] using formula
        · rw [tail.pc, step.pc, pc]
          simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        · intro a frame scratch targetRange
          have shifted : remainingBytes next ≤ (a - targetBase next).toNat := by
            rw [step.count, size, nextTarget]
            exact outside_shifted full targetRange
          rw [tail.exterior a (by rwa [frameNext]) (by rwa [step.stack, sp]) shifted, step.mem]
          exact (work.exterior a (by rwa [frameGuard]) (by rwa [sp])
            (by rw [chunk, target]; exact full.trans targetRange)).trans (by rw [mem])
      · rw [if_neg full]
        have small : remainingBytes s ≤ 64 := by omega
        have chunk : sourceLength guarded = remainingBytes s := by rw [width, Nat.min_eq_right small]
        refine ⟨?_, work.stack.trans sp, work.status.trans status, ?_, ?_, ?_⟩
        · intro i hi
          have effect := work.output i (by rwa [chunk])
          rw [target, source, mem, key, nonce, ctr] at effect
          have below : i < 64 := by omega
          simpa only [Nat.div_eq_of_lt below, Nat.mod_eq_of_lt below, show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] using effect
        · rw [work.pc, if_neg (by omega), pc]
          simp [BitVec.add_assoc]
        · intro a frame scratch targetRange
          rw [← mem]
          exact work.exterior a (by simpa only [frame_sp sp] using frame)
            (by rwa [sp]) (by rwa [chunk, target])
        · intro a n good
          apply work.readable
          rwa [mem]
    exact finished

end Crypto.ChaCha20.ARM64
