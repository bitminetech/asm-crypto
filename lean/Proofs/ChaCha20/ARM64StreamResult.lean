import Proofs.ChaCha20.ARM64Stream

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (enteredState frameMem restoreState restoreRegs restored_register savedRegister
    writeWords_word writeWords_outside read64_eq_of_cells)
open EthLib.Base (byteAtOrZero)

def memoryBuffer (m : Arm64.Memory) (p : Address) (n : Nat) : ByteArray := ⟨(readBytes m p n).toArray⟩

@[simp] theorem memoryBuffer_size (m : Arm64.Memory) (p : Address) (n : Nat) :
    (memoryBuffer m p n).size = n := by simp [memoryBuffer, ByteArray.size]

private theorem memoryBuffer_byte (m : Arm64.Memory) (p : Address) (n i : Nat) (inside : i < n) :
    byteAtOrZero (memoryBuffer m p n) i = UInt8.ofBitVec (m.read8 (atByte p i)) := by
  have fit : i < (memoryBuffer m p n).size := by simpa using inside
  simp only [byteAtOrZero, dif_pos fit]
  change (readBytes m p n)[i] = _
  simp only [readBytes, Vector.getElem_ofFn, atByte]

theorem stream_reference (s t : Arm64.State) (effect : StreamResult s t)
    (limit : (streamCounter s).toNat + (remainingBytes s + 63) / 64 ≤ 2 ^ 32) :
    Crypto.Reference.chacha20Xor (readBytes s.mem (streamKey s) 32) (streamCounter s)
      (readBytes s.mem (streamNonce s) 12) (memoryBuffer s.mem (sourceBase s) (remainingBytes s)) =
      .ok (memoryBuffer t.mem (targetBase s) (remainingBytes s)) := by
  apply xor_from_chunks
  · simpa only [memoryBuffer_size] using limit
  · simp only [memoryBuffer_size]
  · intro block byte within slice
    rw [memoryBuffer_size] at slice
    rw [memoryBuffer_byte _ _ _ _ slice, memoryBuffer_byte _ _ _ _ slice]
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_ofBitVec, UInt8.toBitVec_xor]
    have indexes := offset_in_block block byte within
    simpa only [indexes.1, indexes.2] using effect.bytes (64 * block + byte) slice

def streamSetup (s : Arm64.State) : Arm64.State := installXorArgs (enteredState s 96#64)
def wrapperFrame (s : Arm64.State) : Address := s.sp - 96#64

def runXor (s : Arm64.State) : Arm64.State :=
  let start := runDecoded xorSetup s
  let body := runChunks ((remainingBytes start + 63) / 64) start
  runDecoded xorExit body

structure XorEntry (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (wrapperFrame s &&& 15#64) = 0#64
  savesWritable : ∀ i : Fin 12, s.mem.canWrite (wrapperFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  savesReadable : ∀ i : Fin 12, (streamSetup s).mem.canRead
    (wrapperFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stream : StreamEntry (streamSetup s)
  counterBound : (streamCounter (streamSetup s)).toNat + (remainingBytes (streamSetup s) + 63) / 64 ≤ 2 ^ 32
  savedOutsideTarget : ∀ i < 96, remainingBytes (streamSetup s) ≤
    (atByte (wrapperFrame s) i - targetBase (streamSetup s)).toNat

private theorem stream_setup_sp (s : Arm64.State) : (streamSetup s).sp + 80#64 = wrapperFrame s := by
  change (s.sp - 96#64 - 80#64) + 80#64 = s.sp - 96#64
  rw [BitVec.sub_add_cancel]

private theorem frame_distance (s : Arm64.State) (i : Nat) (inside : i < 96) :
    32 ≤ (atByte (wrapperFrame s) i - frameBase (streamSetup s)).toNat ∧
    68 ≤ (atByte (wrapperFrame s) i - (streamSetup s).sp).toNat := by
  have base : wrapperFrame s = (streamSetup s).sp + 80#64 := (stream_setup_sp s).symm
  have atStack : atByte (wrapperFrame s) i = atByte (streamSetup s).sp (80 + i) := by
    rw [base]
    exact atByte_add _ 80 i
  rw [atStack, atByte_delta _ _ (by omega)]
  have other : atByte (streamSetup s).sp (80 + i) = atByte (frameBase (streamSetup s)) (112 + i) := by
    change (streamSetup s).sp + BitVec.ofNat 64 (80 + i) =
      (streamSetup s).sp - 32#64 + BitVec.ofNat 64 (112 + i)
    simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg]
    rw [BitVec.add_assoc _ (-32#64), ← BitVec.add_assoc (-32#64) 112#64,
      show (-32#64 + 112#64) = 80#64 by decide]
  rw [other, atByte_delta _ _ (by omega)]
  omega

private theorem wrapper_frame_word (s t : Arm64.State)
    (h : StreamResult (streamSetup s) t) (grants : XorEntry s) (i : Fin 12) :
    t.mem.read64 (wrapperFrame s + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  have spilled : (streamSetup s).mem = frameMem s 96#64 := rfl
  rw [← writeWords_word s.mem (wrapperFrame s) (fun i => s.readReg64 (savedRegister i)) 12 i.val i.isLt (by decide)]
  change t.mem.read64 _ = (frameMem s 96#64).read64 _
  rw [← spilled]
  apply read64_eq_of_cells
  intro j
  have idx : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have dist := frame_distance s (8 * i.val + j.val) idx
  exact h.exterior _ dist.1 dist.2 (grants.savedOutsideTarget _ idx)

structure XorResult (s out : Arm64.State) : Prop where
  reference :
    let start := streamSetup s
    Crypto.Reference.chacha20Xor (readBytes start.mem (streamKey start) 32) (streamCounter start)
      (readBytes start.mem (streamNonce start) 12)
      (memoryBuffer start.mem (sourceBase start) (remainingBytes start)) =
      .ok (memoryBuffer out.mem (targetBase start) (remainingBytes start))
  returns : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  status : out.status = .Running
  abiStatus : out.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

attribute [local irreducible] runDecoded runChunks

set_option maxHeartbeats 4600000 in
theorem xor_serial (s : Arm64.State) (entry : XorEntry s) :
    XorResult s (runXor s) := by
  have setup : runDecoded xorSetup s = streamSetup s :=
    xor_setup_effect s entry.aligned entry.frameAligned entry.savesWritable
  have path : runXor s = runDecoded xorExit
      (runChunks ((remainingBytes (streamSetup s) + 63) / 64) (streamSetup s)) := by
    rw [runXor, setup]
  rw [path]
  let start := streamSetup s
  let done := runChunks ((remainingBytes start + 63) / 64) start
  have report : StreamResult start done := stream_body _ start rfl entry.stream
  have frame : done.sp + 80#64 = wrapperFrame s :=
    (congrArg (· + 80#64) report.stack).trans (stream_setup_sp s)
  have aligned : ((done.sp + 80#64) &&& 15#64 == 0#64) = true := by simp [frame, entry.frameAligned]
  have read : ∀ i : Fin 12, done.mem.canRead (done.sp + 80#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [frame]
    exact report.readable _ _ (entry.savesReadable i)
  let popped := ((done.writeReg64 .x0 0#64).advancePC.writeReg64 .sp (done.sp + 80#64)).advancePC
  have poppedFrame : popped.sp = wrapperFrame s := frame
  have poppedMem : popped.mem = done.mem := rfl
  have returned := return_xor done aligned read
  change runDecoded xorExit done = restoreState popped 96#64 at returned
  change XorResult s (runDecoded xorExit done)
  rw [returned]
  have storage : (restoreState popped 96#64).mem = done.mem := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Crypto.Reference.chacha20Xor _ _ _ _ = .ok (memoryBuffer (restoreState popped 96#64).mem _ _)
    rw [storage]
    exact stream_reference start done report entry.counterBound
  · change popped.mem.read64 (popped.sp + 8#64) = _
    rw [poppedMem, poppedFrame]
    exact wrapper_frame_word s done report entry 1
  · change popped.sp + 96#64 = _
    rw [poppedFrame, wrapperFrame, BitVec.sub_add_cancel]
  · change done.status = _
    exact report.status.trans entry.stream.block.live
  · simp (config := {decide := true}) [restoreState, restoreRegs, popped,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0]
  · intro i
    rw [restored_register, poppedMem, poppedFrame]
    exact wrapper_frame_word s done report entry i

private theorem past_offset (p base : Address) (offset : Nat)
    (past : 208 ≤ (p - base).toNat) (small : offset ≤ 208) :
    208 - offset ≤ (p - atByte base offset).toNat := by
  have count := (p - base).isLt
  have shift : p - atByte base offset = (p - base) - BitVec.ofNat 64 offset := by
    simp only [atByte, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [shift, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64)]
  have eq : 2 ^ 64 - offset + (p - base).toNat = (p - base).toNat - offset + 2 ^ 64 := by omega
  rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The wrapper's cumulative stack footprint includes the nested block frame. -/
theorem xor_exterior (s : Arm64.State) (entry : XorEntry s)
    (a : Address) (pastStack : 208 ≤ (a - (s.sp - 208#64)).toNat)
    (pastOutput : remainingBytes (streamSetup s) ≤ (a - targetBase (streamSetup s)).toNat) :
    (runXor s).mem.cells a = s.mem.cells a := by
  let start := streamSetup s
  let done := runChunks ((remainingBytes start + 63) / 64) start
  have setup : runDecoded xorSetup s = start :=
    xor_setup_effect s entry.aligned entry.frameAligned entry.savesWritable
  have report : StreamResult start done := stream_body _ start rfl entry.stream
  have frame : done.sp + 80#64 = wrapperFrame s :=
    (congrArg (· + 80#64) report.stack).trans (stream_setup_sp s)
  have aligned : ((done.sp + 80#64) &&& 15#64 == 0#64) = true := by simp [frame, entry.frameAligned]
  have read : ∀ i : Fin 12, done.mem.canRead (done.sp + 80#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [frame]
    exact report.readable _ _ (entry.savesReadable i)
  have memory : (runXor s).mem = done.mem := by
    rw [runXor, setup]
    change (runDecoded xorExit done).mem = _
    rw [return_xor _ aligned read]
    rfl
  have entrySP : start.sp = s.sp - 176#64 := by
    change s.sp - 96#64 - 80#64 = _
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have callee : frameBase start = s.sp - 208#64 := by
    rw [frameBase, entrySP]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have localSP : start.sp = atByte (s.sp - 208#64) 32 := by
    rw [entrySP]
    simp [atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have saveBase : wrapperFrame s = atByte (s.sp - 208#64) 112 := by
    simp [wrapperFrame, atByte, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have pastScratch : 68 ≤ (a - start.sp).toNat := by
    rw [localSP]
    have outside := past_offset a (s.sp - 208#64) 32 pastStack (by decide)
    omega
  rw [memory]
  have unchanged := report.exterior a (by rw [callee]; omega) pastScratch pastOutput
  rw [unchanged]
  change (frameMem s 96#64).cells a = _
  apply writeWords_outside
  change 96 ≤ (a - wrapperFrame s).toNat
  rw [saveBase]
  exact past_offset a (s.sp - 208#64) 112 pastStack (by decide)

end Crypto.ChaCha20.ARM64
