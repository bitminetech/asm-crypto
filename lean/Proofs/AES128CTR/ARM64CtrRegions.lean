import Proofs.AES128CTR.ARM64EncryptRegions
import Proofs.AES128CTR.ARM64CtrXorReplay

namespace Crypto.AES128CTR.ARM64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_valid
  stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.ChaCha20.ARM64 (CopyWidth)

private def chunkSourceRegion (s : Arm64.State) : Region := ⟨copySource s, copyCount s⟩
private def chunkTargetRegion (s : Arm64.State) : Region := ⟨copyTarget s, copyCount s⟩
private def chunkStreamRegion (s : Arm64.State) : Region := ⟨copyStream s, 64⟩

private structure ChunkRegions (s : Arm64.State) : Prop where
  bounded : copyCount s ≤ 64
  sourceValid : (chunkSourceRegion s).Valid
  targetValid : (chunkTargetRegion s).Valid
  streamValid : (chunkStreamRegion s).Valid
  sourceApart : (chunkSourceRegion s).Disjoint (chunkTargetRegion s)
  streamApart : (chunkStreamRegion s).Disjoint (chunkTargetRegion s)
  sourceRead : ∀ p, (chunkSourceRegion s).Contains p → s.mem.canRead p 1 = true
  targetWrite : ∀ p, (chunkTargetRegion s).Contains p → s.mem.canWrite p 1 = true
  streamRead : ∀ p, (chunkStreamRegion s).Contains p → s.mem.canRead p 1 = true

private theorem chunk_access_of_regions (s : Arm64.State) (r : ChunkRegions s) : CtrChunkAccess s := by
  have offSource (i : Nat) (hi : i < copyCount s) : (chunkSourceRegion s).Contains (atByte (copySource s) i) :=
    caller_region_contains_offset _ r.sourceValid i hi
  have offTarget (i : Nat) (hi : i < copyCount s) : (chunkTargetRegion s).Contains (atByte (copyTarget s) i) :=
    caller_region_contains_offset _ r.targetValid i hi
  have offStream (i : Nat) (hi : i < copyCount s) : (chunkStreamRegion s).Contains (atByte (copyStream s) i) :=
    caller_region_contains_offset _ r.streamValid i (by change i < 64; have := r.bounded; omega)
  have sepSource (i : Nat) (hi : i < copyCount s) (j : Nat) (hj : j < copyCount s) :
      atByte (copySource s) i ≠ atByte (copyTarget s) j := by
    intro equal
    exact r.sourceApart _ ⟨offSource i hi, equal ▸ offTarget j hj⟩
  have sepStream (i : Nat) (hi : i < copyCount s) (j : Nat) (hj : j < copyCount s) :
      atByte (copyStream s) i ≠ atByte (copyTarget s) j := by
    intro equal
    exact r.streamApart _ ⟨offStream i hi, equal ▸ offTarget j hj⟩
  refine ⟨r.bounded, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, sepSource, sepStream⟩
  · change 8 * (copyCount s / 8) ≤ copyCount s
    omega
  · intro i hi
    exact caller_region_read _ _ r.sourceValid r.sourceRead (8 * i) 8 (by change _ ≤ copyCount s; omega)
  · intro i hi
    exact caller_region_read _ _ r.streamValid r.streamRead (8 * i) 8 (by have := r.bounded; change _ ≤ 64; omega)
  · intro i hi
    exact caller_region_write _ _ r.targetValid r.targetWrite (8 * i) 8 (by change _ ≤ copyCount s; omega)
  · intro i hi j hj
    exact sepSource i (by change i < 8 * (copyCount s / 8) at hi; omega) j (by change j < 8 * (copyCount s / 8) at hj; omega)
  · intro i hi j hj
    exact sepStream i (by change i < 8 * (copyCount s / 8) at hi; omega) j (by change j < 8 * (copyCount s / 8) at hj; omega)
  · exact fun i hi => r.sourceRead _ (offSource i hi)
  · exact fun i hi => r.streamRead _ (offStream i hi)
  · exact fun i hi => r.targetWrite _ (offTarget i hi)

def ctrLoopStackRegion (s : Arm64.State) : Region := ⟨s.sp - 384#64, 448⟩
def ctrLoopSourceRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x20, remaining s⟩
def ctrLoopTargetRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x21, remaining s⟩
def ctrLoopKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x19, 704⟩

structure CtrLoopRegions (s : Arm64.State) : Prop where
  available : 384 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  stackValid : (ctrLoopStackRegion s).Valid
  sourceValid : (ctrLoopSourceRegion s).Valid
  targetValid : (ctrLoopTargetRegion s).Valid
  keyValid : (ctrLoopKeyRegion s).Valid
  sourceApartFromStack : (ctrLoopStackRegion s).Disjoint (ctrLoopSourceRegion s)
  targetApartFromStack : (ctrLoopStackRegion s).Disjoint (ctrLoopTargetRegion s)
  keyApartFromStack : (ctrLoopStackRegion s).Disjoint (ctrLoopKeyRegion s)
  sourceApartFromTarget : (ctrLoopSourceRegion s).Disjoint (ctrLoopTargetRegion s)
  keyApartFromTarget : (ctrLoopKeyRegion s).Disjoint (ctrLoopTargetRegion s)
  stackRead : ∀ p, (ctrLoopStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (ctrLoopStackRegion s).Contains p → s.mem.canWrite p 1 = true
  sourceRead : ∀ p, (ctrLoopSourceRegion s).Contains p → s.mem.canRead p 1 = true
  targetWrite : ∀ p, (ctrLoopTargetRegion s).Contains p → s.mem.canWrite p 1 = true
  keyRead : ∀ p, (ctrLoopKeyRegion s).Contains p → s.mem.canRead p 1 = true

private theorem ctr_loop_stream_slice (s : Arm64.State) : regionSlice (ctrLoopStackRegion s) 384 64 = ⟨s.sp, 64⟩ := by
  unfold ctrLoopStackRegion regionSlice
  rw [BitVec.sub_add_cancel]

private theorem ctr_loop_stage_write (s : Arm64.State) (r : CtrLoopRegions s) (i : Fin 8) :
    s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have enough : 384 + 8 * i.val + 8 ≤ (ctrLoopStackRegion s).bytes := by have := i.isLt; change _ ≤ 448; omega
  have access := caller_region_write s.mem _ r.stackValid r.stackWrite (384 + 8 * i.val) 8 enough
  simpa only [ctrLoopStackRegion, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 384 = 384#64 by rfl,
    BitVec.sub_add_cancel] using access

private theorem ctr_encrypt_regions_of_loop {base : BitVec 64} (s entry : Arm64.State) (r : CtrLoopRegions s)
    {events} (ran : CtrNativeRun base s events entry) (sp : entry.sp = s.sp)
    (data : encrypt4Input entry = s.sp) (schedule : entry.readReg64 .x0 = s.readReg64 .x19) : Encrypt4Regions entry := by
  have stack : encryptStackRegion entry = regionSlice (ctrLoopStackRegion s) 0 384 := by
    unfold encryptStackRegion ctrLoopStackRegion stackRegion regionSlice
    rw [sp, BitVec.add_zero]
  have stream : encryptDataRegion entry = regionSlice (ctrLoopStackRegion s) 384 64 := by
    rw [ctr_loop_stream_slice]
    unfold encryptDataRegion
    rw [data]
  have keys : encryptScheduleRegion entry = ctrLoopKeyRegion s := by unfold encryptScheduleRegion ctrLoopKeyRegion; rw [schedule]
  have stackInside (p : BitVec 64) (h : (encryptStackRegion entry).Contains p) : (ctrLoopStackRegion s).Contains p := by
    rw [stack] at h
    exact regionSlice_inside _ 0 384 r.stackValid (by change _ ≤ 448; decide) p h
  have streamInside (p : BitVec 64) (h : (encryptDataRegion entry).Contains p) : (ctrLoopStackRegion s).Contains p := by
    rw [stream] at h
    exact regionSlice_inside _ 384 64 r.stackValid (by change _ ≤ 448; decide) p h
  refine ⟨sp ▸ r.available, sp ▸ r.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stream]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 448; decide)
  · rw [keys]; exact r.keyValid
  · rw [stack, stream]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ 0 384 384 64 r.stackValid (by decide) (by change _ ≤ 448; decide)
  · rw [keys]; exact fun p h => r.keyApartFromStack p ⟨stackInside p h.1, h.2⟩
  · rw [keys]; exact fun p h => r.keyApartFromStack p ⟨streamInside p h.1, h.2⟩
  · exact fun p h => ran.keeps_read p 1 (r.stackRead p (stackInside p h))
  · exact fun p h => (ran.keeps_write p 1).trans (r.stackWrite p (stackInside p h))
  · exact fun p h => ran.keeps_read p 1 (r.stackRead p (streamInside p h))
  · exact fun p h => (ran.keeps_write p 1).trans (r.stackWrite p (streamInside p h))
  · rw [keys]; exact fun p h => ran.keeps_read p 1 (r.keyRead p h)

private theorem ctr_chunk_regions_of_loop {base : BitVec 64} (s ready : Arm64.State) (r : CtrLoopRegions s)
    {events} (ran : CtrNativeRun base s events ready) (size : copyCount ready = min 64 (remaining s))
    (source : copySource ready = s.readReg64 .x20) (target : copyTarget ready = s.readReg64 .x21)
    (stream : copyStream ready = s.sp) : ChunkRegions ready := by
  have sourceFits : 0 + copyCount ready ≤ (ctrLoopSourceRegion s).bytes := by
    change _ ≤ remaining s
    rw [Nat.zero_add, size]
    exact Nat.min_le_right _ _
  have targetFits : 0 + copyCount ready ≤ (ctrLoopTargetRegion s).bytes := sourceFits
  have validSize : copyCount ready ≤ 64 := by rw [size]; exact Nat.min_le_left _ _
  have sourceRegion : chunkSourceRegion ready = regionSlice (ctrLoopSourceRegion s) 0 (copyCount ready) := by
    simp only [chunkSourceRegion, ctrLoopSourceRegion, regionSlice, source, BitVec.add_zero]
  have targetRegion : chunkTargetRegion ready = regionSlice (ctrLoopTargetRegion s) 0 (copyCount ready) := by
    simp only [chunkTargetRegion, ctrLoopTargetRegion, regionSlice, target, BitVec.add_zero]
  have streamRegion : chunkStreamRegion ready = regionSlice (ctrLoopStackRegion s) 384 64 := by
    rw [ctr_loop_stream_slice]; unfold chunkStreamRegion; rw [stream]
  have srcIn (p : BitVec 64) (h : (chunkSourceRegion ready).Contains p) : (ctrLoopSourceRegion s).Contains p := by
    rw [sourceRegion] at h
    exact regionSlice_inside _ 0 _ r.sourceValid sourceFits p h
  have dstIn (p : BitVec 64) (h : (chunkTargetRegion ready).Contains p) : (ctrLoopTargetRegion s).Contains p := by
    rw [targetRegion] at h
    exact regionSlice_inside _ 0 _ r.targetValid targetFits p h
  have streamIn (p : BitVec 64) (h : (chunkStreamRegion ready).Contains p) : (ctrLoopStackRegion s).Contains p := by
    rw [streamRegion] at h
    exact regionSlice_inside _ 384 64 r.stackValid (by change _ ≤ 448; decide) p h
  refine ⟨validSize, ?_, ?_, ?_, disjoint_subsets r.sourceApartFromTarget srcIn dstIn,
    disjoint_subsets r.targetApartFromStack streamIn dstIn, ?_, ?_, ?_⟩
  · rw [sourceRegion]; exact regionSlice_valid _ _ _ r.sourceValid sourceFits
  · rw [targetRegion]; exact regionSlice_valid _ _ _ r.targetValid targetFits
  · rw [streamRegion]; exact regionSlice_valid _ _ _ r.stackValid (by change _ ≤ 448; decide)
  · exact fun p h => ran.keeps_read p 1 (r.sourceRead p (srcIn p h))
  · exact fun p h => (ran.keeps_write p 1).trans (r.targetWrite p (dstIn p h))
  · exact fun p h => ran.keeps_read p 1 (r.stackRead p (streamIn p h))

set_option maxRecDepth 8192 in
theorem ctr_iteration_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : CtrLoopRegions s)
    (count : s.readReg64 .x22 ≠ 0#64) (pc : s.pc = CtrRoutine.xor.address base + 0x40#64)
    (live : s.status = .Running) (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : CtrIterationAccess s := by
  let start := ctrBatchStart s
  let entry := batchEncryptEntry start
  let cipher := ctrCipherBatch s
  let ready := ctrIterationCopy s
  have initial := ctr_batch_start_observed base s count pc live code
  obtain ⟨zero, _, sp, _, cursor, startSource, startTarget, startLeft, regs⟩ := ctr_batch_start_effect s count
  have startPC : start.pc = CtrRoutine.xor.address base + 0x48#64 := by rw [cursor, pc, BitVec.add_assoc]; rfl
  have stageWrite (i : Fin 8) : start.mem.canWrite (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp, initial.keeps_write]
    exact ctr_loop_stage_write s r i
  obtain ⟨prepared, callee⟩ := batch_encrypt_entry_observed base start zero stageWrite startPC initial.done_running (initial.keeps_code code)
  have called := initial.append prepared
  obtain ⟨buffer, schedule, link, _, _, stack, _⟩ := batch_encrypt_entry_effect start zero stageWrite
  have e := ctr_encrypt_regions_of_loop s entry r called (stack.trans sp) (buffer.trans sp) (schedule.trans regs.1)
  have codeAtCall := called.keeps_code code
  obtain ⟨frame, body⟩ := encrypt_access_of_regions base entry e callee called.done_running codeAtCall (called.keeps_literals literals)
  have aes := encrypt4_native_observed base entry frame body callee called.done_running codeAtCall
  have done : CtrNativeRun base s _ cipher := called.append aes
  obtain ⟨_, afterSP, _, returnPC, _, _⟩ := encrypt4_execution_effect entry frame body
  have atCopy : cipher.pc = CtrRoutine.xor.address base + 0x88#64 := by
    change (executeEncrypt4 entry).pc = _
    rw [returnPC, link, startPC, BitVec.add_assoc]
    rfl
  obtain ⟨_, source, target, length, _, _⟩ := ctr_batch_registers start zero stageWrite frame body
  obtain ⟨chunk, _, outStream, outSource, outTarget, _, _, status, _, _⟩ := copy_setup_effect cipher
  have setup := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.2.2.2.2.2 atCopy
    (done.keeps_code code) (status.trans done.done_running)
  have readies : CtrNativeRun base s _ ready := done.append setup
  have size : copyCount ready = min 64 (remaining s) := by
    change (ready.readReg64 .x9).toNat = _
    rw [show ready.readReg64 .x9 = _ from chunk, show cipher.readReg64 .x22 = _ from length.trans startLeft,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.min_le_left 64 (s.readReg64 .x22).toNat; omega)]
    rfl
  have grants := ctr_chunk_regions_of_loop s ready r readies size (outSource.trans (source.trans startSource))
    (outTarget.trans (target.trans startTarget)) (outStream.trans (afterSP.trans (stack.trans sp)))
  exact ⟨count, ctr_loop_stage_write s r, frame, body, chunk_access_of_regions ready grants⟩

private theorem ctr_loop_regions_after {base : BitVec 64} {s out : Arm64.State} {events : List Crypto.ARM64.Imported.InstructionObservation}
    (r : CtrLoopRegions s) (run : CtrNativeRun base s events out) (n : Nat)
    (source : out.readReg64 .x20 = atByte (s.readReg64 .x20) n) (target : out.readReg64 .x21 = atByte (s.readReg64 .x21) n)
    (size : n + remaining out ≤ remaining s) (keys : out.readReg64 .x19 = s.readReg64 .x19) (sp : out.sp = s.sp) : CtrLoopRegions out := by
  have stack : ctrLoopStackRegion out = ctrLoopStackRegion s := by unfold ctrLoopStackRegion; rw [sp]
  have key : ctrLoopKeyRegion out = ctrLoopKeyRegion s := by unfold ctrLoopKeyRegion; rw [keys]
  have src : ctrLoopSourceRegion out = regionSlice (ctrLoopSourceRegion s) n (remaining out) := by
    unfold ctrLoopSourceRegion regionSlice
    rw [source]
    rfl
  have dst : ctrLoopTargetRegion out = regionSlice (ctrLoopTargetRegion s) n (remaining out) := by
    unfold ctrLoopTargetRegion regionSlice
    rw [target]
    rfl
  have srcIn (p : BitVec 64) (h : (ctrLoopSourceRegion out).Contains p) : (ctrLoopSourceRegion s).Contains p := by
    rw [src] at h
    exact regionSlice_inside _ n _ r.sourceValid size p h
  have dstIn (p : BitVec 64) (h : (ctrLoopTargetRegion out).Contains p) : (ctrLoopTargetRegion s).Contains p := by
    rw [dst] at h
    exact regionSlice_inside _ n _ r.targetValid size p h
  refine ⟨sp ▸ r.available, sp ▸ r.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, disjoint_subsets r.sourceApartFromTarget srcIn dstIn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack]; exact r.stackValid
  · rw [src]; exact regionSlice_valid _ n _ r.sourceValid size
  · rw [dst]; exact regionSlice_valid _ n _ r.targetValid size
  · rw [key]; exact r.keyValid
  · rw [stack]; exact disjoint_subsets r.sourceApartFromStack (fun _ h => h) srcIn
  · rw [stack]; exact disjoint_subsets r.targetApartFromStack (fun _ h => h) dstIn
  · rw [stack, key]; exact r.keyApartFromStack
  · rw [key]; exact disjoint_subsets r.keyApartFromTarget (fun _ h => h) dstIn
  · rw [stack]; exact fun p h => run.keeps_read p 1 (r.stackRead p h)
  · rw [stack]; exact fun p h => (run.keeps_write p 1).trans (r.stackWrite p h)
  · exact fun p h => run.keeps_read p 1 (r.sourceRead p (srcIn p h))
  · exact fun p h => (run.keeps_write p 1).trans (r.targetWrite p (dstIn p h))
  · rw [key]; exact fun p h => run.keeps_read p 1 (r.keyRead p h)

set_option maxRecDepth 8192 in
theorem ctr_loop_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : CtrLoopRegions s)
    (pc : s.pc = CtrRoutine.xor.address base + 0x40#64) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) (n : Nat) (bound : n ≤ ctrBatches s) :
    ∀ i < n, CtrIterationAccess (runCtrBatches s i) := by
  induction n with
  | zero => exact fun i h => (Nat.not_lt_zero i h).elim
  | succ n ih =>
    have earlier := ih (by omega)
    let prior := runCtrBatches s n
    have front := ctr_batches_observed base s n earlier pc live code
    obtain ⟨left, source, target, keys, _, _, sp, _, cursor⟩ := ctr_batches_effect s n earlier
    have fits : completed s n + remaining prior ≤ remaining s := by rw [left, completed]; omega
    have ready := ctr_loop_regions_after r front (completed s n) source target fits keys sp
    have active : prior.readReg64 .x22 ≠ 0#64 := by
      intro zero
      have used := left
      change (prior.readReg64 .x22).toNat = _ at used
      rw [zero] at used
      change 0 = remaining s - 64 * n at used
      unfold ctrBatches at bound
      omega
    have last := ctr_iteration_access_of_regions base prior ready active (cursor.trans pc) front.done_running
      (front.keeps_code code) (front.keeps_literals literals)
    intro i hi
    by_cases previous : i < n
    · exact earlier i previous
    · have equal : i = n := by omega
      subst i
      exact last

theorem outside_ctr_batch_of_region (s : Arm64.State) (p : BitVec 64) (valid : (ctrLoopStackRegion s).Valid)
    (outside : ¬(ctrLoopStackRegion s).Contains p) : OutsideCtrBatch s p := by
  let stack := ctrLoopStackRegion s
  have limit (offset size : Nat) (fits : offset + size ≤ 448) :
      size ≤ (p - (stack.base + BitVec.ofNat 64 offset)).toNat :=
    caller_outside_delta (regionSlice stack offset size) (regionSlice_valid stack offset size valid fits) p
      (fun hit => outside (regionSlice_inside stack offset size valid fits p hit))
  have scratch : stack.base = s.sp - 96#64 - 288#64 := by unfold stack ctrLoopStackRegion; rw [BitVec.sub_sub]; rfl
  have frame : stack.base + 288#64 = s.sp - 96#64 := by
    rw [scratch, BitVec.sub_add_cancel]
  have column : stack.base + 224#64 = s.sp - 96#64 - 64#64 := by
    rw [scratch, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := limit 384 64 (by decide)
    change 64 ≤ (p - (regionSlice stack 384 64).base).toNat at h
    rw [show regionSlice stack 384 64 = ⟨s.sp, 64⟩ from ctr_loop_stream_slice s] at h
    exact h
  · simpa only [show BitVec.ofNat 64 288 = 288#64 by rfl, frame] using limit 288 96 (by decide)
  · intro slot
    simpa only [sboxSlot, scratch] using limit (64 * slot.val) 64 (by have := slot.isLt; omega)
  · simpa only [sboxSavedBase, scratch] using limit 256 32 (by decide)
  · simpa only [show BitVec.ofNat 64 224 = 224#64 by rfl, column] using limit 224 64 (by decide)

theorem ctr_key_separation_of_regions (s : Arm64.State) (r : CtrLoopRegions s) : CtrKeySeparation s := by
  have inKeys (round : Fin 11) (lane byte : Fin 8) :
      (ctrLoopKeyRegion s).Contains (atByte (planeAddress (ctrKeySlot s round) lane) byte.val) := by
    have fits : 64 * round.val + 8 * lane.val + byte.val < (ctrLoopKeyRegion s).bytes := by
      have := round.isLt
      have := lane.isLt
      have := byte.isLt
      change _ < 704
      omega
    simpa only [ctrLoopKeyRegion, ctrKeySlot, planeAddress, atByte, BitVec.ofNat_add, BitVec.add_assoc] using
      caller_region_contains_offset (ctrLoopKeyRegion s) r.keyValid _ fits
  constructor
  · intro round lane byte
    exact outside_ctr_batch_of_region s _ r.stackValid (fun h => r.keyApartFromStack _ ⟨h, inKeys round lane byte⟩)
  · intro round lane byte
    exact caller_outside_delta _ r.targetValid _ (fun h => r.keyApartFromTarget _ ⟨inKeys round lane byte, h⟩)

theorem ctr_payload_separation_of_regions (s : Arm64.State) (r : CtrLoopRegions s) : CtrPayloadSeparation s := by
  constructor
  · intro i h
    have here := caller_region_contains_offset (ctrLoopSourceRegion s) r.sourceValid i h
    exact outside_ctr_batch_of_region s _ r.stackValid (fun h => r.sourceApartFromStack _ ⟨h, here⟩)
  · intro i h
    have here := caller_region_contains_offset (ctrLoopTargetRegion s) r.targetValid i h
    exact outside_ctr_batch_of_region s _ r.stackValid (fun h => r.targetApartFromStack _ ⟨h, here⟩)
  · intro i h
    have here := caller_region_contains_offset (ctrLoopSourceRegion s) r.sourceValid i h
    exact caller_outside_delta _ r.targetValid _ (fun h => r.sourceApartFromTarget _ ⟨here, h⟩)

def ctrXorStackRegion (s : Arm64.State) : Region := stackRegion s.sp 544
def ctrXorCounterRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 16⟩
def ctrXorSourceRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, (s.readReg64 .x4).toNat⟩
def ctrXorTargetRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x3, (s.readReg64 .x4).toNat⟩
def ctrXorKeyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 704⟩

structure CtrXorRegions (s : Arm64.State) : Prop where
  available : 544 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  counterValid : (ctrXorCounterRegion s).Valid
  sourceValid : (ctrXorSourceRegion s).Valid
  targetValid : (ctrXorTargetRegion s).Valid
  keyValid : (ctrXorKeyRegion s).Valid
  counterApartFromStack : (ctrXorStackRegion s).Disjoint (ctrXorCounterRegion s)
  sourceApartFromStack : (ctrXorStackRegion s).Disjoint (ctrXorSourceRegion s)
  targetApartFromStack : (ctrXorStackRegion s).Disjoint (ctrXorTargetRegion s)
  keyApartFromStack : (ctrXorStackRegion s).Disjoint (ctrXorKeyRegion s)
  sourceApartFromTarget : (ctrXorSourceRegion s).Disjoint (ctrXorTargetRegion s)
  keyApartFromTarget : (ctrXorKeyRegion s).Disjoint (ctrXorTargetRegion s)
  stackRead : ∀ p, (ctrXorStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (ctrXorStackRegion s).Contains p → s.mem.canWrite p 1 = true
  counterRead : ∀ p, (ctrXorCounterRegion s).Contains p → s.mem.canRead p 1 = true
  sourceRead : ∀ p, (ctrXorSourceRegion s).Contains p → s.mem.canRead p 1 = true
  targetWrite : ∀ p, (ctrXorTargetRegion s).Contains p → s.mem.canWrite p 1 = true
  keyRead : ∀ p, (ctrXorKeyRegion s).Contains p → s.mem.canRead p 1 = true

private def xorSavedRegion (s : Arm64.State) : Region := stackRegion s.sp 96

private theorem xor_save_valid (s : Arm64.State) (r : CtrXorRegions s) : (xorSavedRegion s).Valid :=
  stackRegion_valid _ _ (by have := r.available; omega)

private theorem xor_save_in_stack (s : Arm64.State) (r : CtrXorRegions s) (p : BitVec 64)
    (inside : (xorSavedRegion s).Contains p) : (ctrXorStackRegion s).Contains p := by
  have slice : regionSlice (ctrXorStackRegion s) 448 96 = xorSavedRegion s := stackRegion_slice _ 544 448 96 (by decide)
  exact regionSlice_inside _ 448 96 (stackRegion_valid _ _ r.available) (by change _ ≤ 544; decide) p (slice ▸ inside)

theorem xor_entry_access_of_regions (s : Arm64.State) (r : CtrXorRegions s) : CtrXorEntryAccess s := by
  have saved := xor_save_valid s r
  have stackAligned : (savedFrame s).toNat % 16 = 0 := stackRegion_aligned _ _ r.aligned (by decide) (by have := r.available; omega)
  refine ⟨beq_iff_eq.mpr (alignment_mask r.aligned), alignment_mask stackAligned, ?_, ?_, ?_⟩
  · intro i
    exact caller_region_write _ _ saved (fun p h => r.stackWrite p (xor_save_in_stack s r p h)) (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 96; omega)
  · intro i
    exact caller_region_read _ _ r.counterValid r.counterRead (8 * i.val) 8 (by have := i.isLt; change _ ≤ 16; omega)
  · intro i j
    apply caller_outside_delta _ saved
    intro savedByte
    have bound : 8 * i.val + j.val < (ctrXorCounterRegion s).bytes := by have := i.isLt; have := j.isLt; change _ < 16; omega
    have counterByte := caller_region_contains_offset _ r.counterValid _ bound
    apply r.counterApartFromStack _ ⟨xor_save_in_stack s r _ savedByte, ?_⟩
    simpa only [ctrXorCounterRegion, BitVec.ofNat_add, BitVec.add_assoc] using counterByte

set_option maxRecDepth 8192 in
private theorem xor_loop_regions_of_entry {base : BitVec 64} (s : Arm64.State) (r : CtrXorRegions s)
    (a : CtrXorEntryAccess s) {events : List Crypto.ARM64.Imported.InstructionObservation}
    (path : CtrNativeRun base s events (ctrXorEntry s)) : CtrLoopRegions (ctrXorEntry s) := by
  let start := ctrXorEntry s
  have top : start.sp = s.sp - 160#64 := by
    rw [(ctr_xor_entry_effect s a).2.2.2.2.2.2.2.1, savedFrame, BitVec.sub_sub]
    rfl
  have stack : ctrLoopStackRegion start = regionSlice (ctrXorStackRegion s) 0 448 := by
    unfold ctrLoopStackRegion ctrXorStackRegion regionSlice stackRegion
    rw [top, BitVec.sub_sub, BitVec.add_zero]
    rfl
  obtain ⟨_, keys, read, written, count, _, _, _, _, _⟩ := ctr_xor_entry_effect s a
  have source : ctrLoopSourceRegion start = ctrXorSourceRegion s := by unfold ctrLoopSourceRegion ctrXorSourceRegion remaining; rw [read, count]
  have target : ctrLoopTargetRegion start = ctrXorTargetRegion s := by unfold ctrLoopTargetRegion ctrXorTargetRegion remaining; rw [written, count]
  have key : ctrLoopKeyRegion start = ctrXorKeyRegion s := by unfold ctrLoopKeyRegion ctrXorKeyRegion; rw [keys]
  have valid : (ctrXorStackRegion s).Valid := stackRegion_valid _ _ r.available
  have endFrame : (s.sp - 160#64).toNat + 160 = s.sp.toNat := frame_base_end _ _ (by have := r.available; omega)
  have inside (p : BitVec 64) (h : (ctrLoopStackRegion start).Contains p) : (ctrXorStackRegion s).Contains p := by
    rw [stack] at h
    exact regionSlice_inside _ 0 448 valid (by change _ ≤ 544; decide) p h
  refine ⟨by rw [top]; have := r.available; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [top]
    exact stackRegion_aligned _ 160 r.aligned (by decide) (by have := r.available; omega)
  · rw [stack]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 544; decide)
  · rw [source]; exact r.sourceValid
  · rw [target]; exact r.targetValid
  · rw [key]; exact r.keyValid
  · rw [source]; exact disjoint_subsets r.sourceApartFromStack inside (fun _ h => h)
  · rw [target]; exact disjoint_subsets r.targetApartFromStack inside (fun _ h => h)
  · rw [key]; exact disjoint_subsets r.keyApartFromStack inside (fun _ h => h)
  · rw [source, target]; exact r.sourceApartFromTarget
  · rw [key, target]; exact r.keyApartFromTarget
  · exact fun p h => path.keeps_read p 1 (r.stackRead p (inside p h))
  · exact fun p h => (path.keeps_write p 1).trans (r.stackWrite p (inside p h))
  · rw [source]; exact fun p h => path.keeps_read p 1 (r.sourceRead p h)
  · rw [target]; exact fun p h => (path.keeps_write p 1).trans (r.targetWrite p h)
  · rw [key]; exact fun p h => path.keeps_read p 1 (r.keyRead p h)

set_option maxRecDepth 8192 in
theorem ctr_xor_access_of_regions (base : BitVec 64) (s : Arm64.State) (r : CtrXorRegions s)
    (pc : s.pc = CtrRoutine.xor.address base) (live : s.status = .Running)
    (code : CtrCodeLoaded base s.mem) (literals : CtrLiteralsLoaded base s.mem) : CtrXorCallAccess s := by
  let start := ctrXorEntry s
  have entry := xor_entry_access_of_regions s r
  obtain ⟨_, _, _, _, _, _, _, _, status, cursor⟩ := ctr_xor_entry_effect s entry
  have decode : runDecoded ctrXorEnterCode s = start := by
    simp only [start, ctrXorEnterCode, ctrXorEntry, Crypto.Poly1305.ARM64.run_append]
  have active : (runDecoded ctrXorEnterCode s).status = .Running := by rw [decode]; exact status.trans live
  have path := native_observed_fragment (routine := .xor) ctr_xor_replay_bound.1 (pc.trans (BitVec.add_zero _).symm) code active
  rw [decode] at path
  have ready := xor_loop_regions_of_entry s r entry path
  have atLoop : start.pc = CtrRoutine.xor.address base + 0x40#64 := cursor.trans (congrArg (· + 0x40#64) pc)
  have stages := ctr_loop_access_of_regions base start ready atLoop path.done_running (path.keeps_code code) (path.keeps_literals literals)
    (ctrBatches start) (Nat.le_refl _)
  have valid := xor_save_valid s r
  refine ⟨entry, stages, ctr_key_separation_of_regions start ready, ctr_payload_separation_of_regions start ready, ?_, ?_, ?_⟩
  · intro i
    exact caller_region_read _ _ valid (fun p h => r.stackRead p (xor_save_in_stack s r p h)) (8 * i.val) 8
      (by have := i.isLt; change _ ≤ 96; omega)
  · intro i bound
    exact caller_outside_delta _ valid _
      (fun h => r.sourceApartFromStack _ ⟨xor_save_in_stack s r _ h, caller_region_contains_offset _ r.sourceValid i bound⟩)
  · intro i j
    apply caller_outside_delta _ r.targetValid
    intro overlap
    have fits : 8 * i.val + j.val < (xorSavedRegion s).bytes := by have := i.isLt; have := j.isLt; change _ < 96; omega
    have inSave := caller_region_contains_offset _ valid _ fits
    apply r.targetApartFromStack _ ⟨xor_save_in_stack s r _ ?_, overlap⟩
    simpa only [xorSavedRegion, stackRegion, savedFrame, atByte, BitVec.ofNat_add, BitVec.add_assoc] using inSave

end Crypto.AES128CTR.ARM64
