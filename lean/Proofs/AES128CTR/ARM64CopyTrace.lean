import Proofs.AES128CTR.ARM64CopyReplay
import Proofs.Poly1305.ARM64AeadTraceFragments
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.ChaCha20.ARM64 (CopyWidth)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent branchEvent run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length)

def copyBodyEvents (w : CopyWidth) (pc sp src stream dst : BitVec 64) : List InstructionObservation :=
  stepEvents pc sp [[⟨false, src, w.bytes⟩], [⟨false, stream, w.bytes⟩], [], [⟨true, dst, w.bytes⟩], []]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem copy_body_events (w : CopyWidth) (s : Arm64.State) (rights : XorGrants w s) :
    decodedEvents (xorCode w) s = copyBodyEvents w s.pc s.sp (copySource s) (copyStream s) (copyTarget s) := by
  obtain ⟨source, stream, target⟩ := rights
  cases w <;>
    simp (config := {decide := true}) [CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, Arm64.Reg.x20, Arm64.Reg.x10, Arm64.Reg.x21] at source stream target
  all_goals
    simp (config := {decide := true}) [copyBodyEvents, copySource, copyStream, copyTarget, stepEvents, nextEvent,
      xorCode, decodedEvents, instructionObservation, dataAccesses, CopyWidth.regWidth, CopyWidth.memoryWidth,
      CopyWidth.bytes, CopyWidth.delta, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr,
      Arm64.evalLogical, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.shiftVal, Arm64.shift64, Arm64.shift32,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg32, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, Arm64.MemWidth.bytes, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x20, Arm64.Reg.x21, BitVec.truncate_eq_setWidth,
      source, stream, target, BitVec.add_assoc]

def copyGuardEvents (w : CopyWidth) (pc sp : BitVec 64) (count : Nat) : List InstructionObservation :=
  match w with
  | .word => [nextEvent pc sp [], branchEvent (pc + 4#64) sp (if count < 8 then pc + 32#64 else pc + 8#64)]
  | .byte => [branchEvent pc sp (if count < 1 then pc + (-124#64) else pc + 4#64)]

theorem copy_guard_events (w : CopyWidth) (s : Arm64.State) :
    decodedEvents (copyGuard w) s = copyGuardEvents w s.pc s.sp (copyCount s) := by
  have result := copy_guard_effect w s
  cases w
  · change [InstructionObservation.mk s.pc (runDecoded (copyGuard .byte) s).pc s.sp (runDecoded (copyGuard .byte) s).sp []] = _
    rw [result.2.2.1, result.2.2.2.2]
    by_cases h : (s.readReg64 .x9).toNat < 1 <;> simp [copyGuardEvents, branchEvent, CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, copyCount, h]
  · let cmp := (copyGuard .word).head!
    have pc : (Arm64.execInstWithSvc Arm64.noSyscalls cmp s).pc = s.pc + 4#64 := rfl
    have sp : (Arm64.execInstWithSvc Arm64.noSyscalls cmp s).sp = s.sp := by
      exact Crypto.ARM64.Imported.stack_preserving_sp cmp s (by decide)
    change [InstructionObservation.mk s.pc (Arm64.execInstWithSvc Arm64.noSyscalls cmp s).pc s.sp
        (Arm64.execInstWithSvc Arm64.noSyscalls cmp s).sp [],
      InstructionObservation.mk (Arm64.execInstWithSvc Arm64.noSyscalls cmp s).pc (runDecoded (copyGuard .word) s).pc
        (Arm64.execInstWithSvc Arm64.noSyscalls cmp s).sp (runDecoded (copyGuard .word) s).sp []] = _
    rw [pc, sp, result.2.2.1, result.2.2.2.2]
    by_cases h : (s.readReg64 .x9).toNat < 8 <;> simp [copyGuardEvents, nextEvent, branchEvent, CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, copyCount, h]

structure CopyPublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  source : copySource s = copySource t
  stream : copyStream s = copyStream t
  target : copyTarget s = copyTarget t
  count : s.readReg64 .x9 = t.readReg64 .x9

theorem CopyPublic.guard {w : CopyWidth} {s t : Arm64.State} (h : CopyPublic s t) :
    CopyPublic (runDecoded (copyGuard w) s) (runDecoded (copyGuard w) t) := by
  obtain ⟨_, sRegs, sStack, _, sPC⟩ := copy_guard_effect w s
  obtain ⟨_, tRegs, tStack, _, tPC⟩ := copy_guard_effect w t
  constructor
  · rw [sPC, tPC, h.pc, h.count]
  · rw [sStack, tStack, h.sp]
  · simpa only [copySource, Arm64.State.readReg64, sRegs, tRegs] using h.source
  · simpa only [copyStream, Arm64.State.readReg64, sRegs, tRegs] using h.stream
  · simpa only [copyTarget, Arm64.State.readReg64, sRegs, tRegs] using h.target
  · simpa only [Arm64.State.readReg64, sRegs, tRegs] using h.count

private theorem repeat_public (w : CopyWidth) (s t : Arm64.State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents [copyRepeat w] s = decodedEvents [copyRepeat w] t := by
  simp [decodedEvents, copyRepeat, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.State.setPC, pc, sp]

set_option maxRecDepth 8192 in
theorem copy_step_public (w : CopyWidth) (s t : Arm64.State) (same : CopyPublic s t)
    (left : XorGrants w s) (right : XorGrants w t) (enough : w.bytes ≤ copyCount s) :
    decodedEvents (copyGuard w ++ xorCode w ++ [copyRepeat w]) s =
      decodedEvents (copyGuard w ++ xorCode w ++ [copyRepeat w]) t ∧
    CopyPublic (runCopyStep w s) (runCopyStep w t) := by
  let leftGuard := runDecoded (copyGuard w) s
  let rightGuard := runDecoded (copyGuard w) t
  have after := same.guard (w := w)
  have rightEnough : w.bytes ≤ copyCount t := by
    simpa only [copyCount, same.count] using enough
  have grant (u : Arm64.State) (g : XorGrants w u) : XorGrants w (runDecoded (copyGuard w) u) := by
    obtain ⟨mem, regs, _, _, _⟩ := copy_guard_effect w u
    exact ⟨by simpa only [Arm64.Reg.x20, Arm64.State.readReg64, mem, regs] using g.source,
      by simpa only [Arm64.Reg.x10, Arm64.State.readReg64, mem, regs] using g.stream,
      by simpa only [Arm64.Reg.x21, Arm64.State.readReg64, mem, regs] using g.target⟩
  have lx := xor_effect w leftGuard (grant s left)
  have rx := xor_effect w rightGuard (grant t right)
  have bodyPC := lx.2.2.2.2.2.2.2.2.trans
    ((congrArg (· + 20#64) after.pc).trans rx.2.2.2.2.2.2.2.2.symm)
  have bodySP := lx.2.2.2.2.2.2.1.trans (after.sp.trans rx.2.2.2.2.2.2.1.symm)
  obtain ⟨_, sSrc, sStream, sDst, sCount, _, sSP, _, sPC, _⟩ := copy_step_effect w s left enough
  obtain ⟨_, tSrc, tStream, tDst, tCount, _, tSP, _, tPC, _⟩ := copy_step_effect w t right rightEnough
  refine ⟨?_, ⟨sPC.trans (same.pc.trans tPC.symm), sSP.trans (same.sp.trans tSP.symm), ?_, ?_, ?_, ?_⟩⟩
  · rw [List.append_assoc, decodedEvents_append, decodedEvents_append, decodedEvents_append, decodedEvents_append,
      copy_guard_events, copy_guard_events]
    rw [same.pc, same.sp, show copyCount s = copyCount t from congrArg BitVec.toNat same.count]
    rw [copy_body_events w leftGuard (grant s left), copy_body_events w rightGuard (grant t right),
      after.pc, after.sp, after.source, after.stream, after.target, repeat_public _ _ _ bodyPC bodySP]
  · simpa only [copySource, sSrc, tSrc, same.source] using congrArg (· + BitVec.ofNat 64 w.bytes) same.source
  · simpa only [copyStream, sStream, tStream, same.stream] using congrArg (· + BitVec.ofNat 64 w.bytes) same.stream
  · simpa only [copyTarget, sDst, tDst, same.target] using congrArg (· + BitVec.ofNat 64 w.bytes) same.target
  · rw [sCount, tCount, same.count]

private theorem copy_guard_native (base : BitVec 64) (w : CopyWidth) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (copyGuardOffset w))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (decodedEvents (copyGuard w) s) (runDecoded (copyGuard w) s) :=
  native_observed_fragment (routine := .xor) (copy_replay_bound w).1 pc loaded ((copy_guard_effect w s).2.2.2.1.trans live)

set_option maxRecDepth 8192 in
private theorem copy_step_native (base : BitVec 64) (w : CopyWidth) (s : Arm64.State)
    (rights : XorGrants w s) (enough : w.bytes ≤ copyCount s)
    (pc : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (copyGuardOffset w))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (decodedEvents (copyGuard w ++ xorCode w ++ [copyRepeat w]) s) (runCopyStep w s) := by
  let guarded := runDecoded (copyGuard w) s
  have front := copy_guard_native base w s pc live loaded
  have atBody : guarded.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (xorOffset w) := by
    change (runDecoded (copyGuard w) s).pc = _
    have accepted : ¬ (s.readReg64 .x9).toNat < w.bytes := Nat.not_lt_of_le enough
    rw [(copy_guard_effect w s).2.2.2.2, if_neg accepted, pc, BitVec.add_assoc]
    cases w <;> rfl
  have running : (runCopyStep w s).status = .Running :=
    (copy_step_effect w s rights enough).2.2.2.2.2.2.2.1.trans live
  unfold runCopyStep at running ⊢
  rw [List.append_assoc, run_append] at running ⊢
  rw [decodedEvents_append]
  exact front.append (native_observed_fragment (routine := .xor) (copy_replay_bound w).2 atBody
    (front.keeps_code loaded) running)

def copyLoopEvents (w : CopyWidth) : Nat → Arm64.State → List InstructionObservation
  | 0, _ => []
  | n + 1, s => decodedEvents (copyGuard w ++ xorCode w ++ [copyRepeat w]) s ++ copyLoopEvents w n (runCopyStep w s)

theorem copy_loop_native (base : BitVec 64) (w : CopyWidth) (n : Nat) (s : Arm64.State)
    (access : CtrCopyAccess w n s) (pc : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (copyGuardOffset w))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (copyLoopEvents w n s) (runCopy w n s) := by
  induction n generalizing s with
  | zero => exact .nil _ live
  | succ n ih =>
    obtain ⟨grants, enough, _, nextAccess⟩ := copy_step_access w n s access
    have front := copy_step_native base w s grants enough pc live loaded
    obtain ⟨_, _, _, _, _, _, _, status, cursor, _⟩ := copy_step_effect w s grants enough
    exact front.append (ih _ nextAccess (cursor.trans pc) (status.trans live) (front.keeps_code loaded))

theorem copy_loop_public (w : CopyWidth) (n : Nat) (s t : Arm64.State) (same : CopyPublic s t)
    (left : CtrCopyAccess w n s) (right : CtrCopyAccess w n t) :
    copyLoopEvents w n s = copyLoopEvents w n t ∧ CopyPublic (runCopy w n s) (runCopy w n t) := by
  induction n generalizing s t with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    obtain ⟨ls, enough, _, leftNext⟩ := copy_step_access w n s left
    obtain ⟨rs, _, _, rightNext⟩ := copy_step_access w n t right
    obtain ⟨head, related⟩ := copy_step_public w s t same ls rs enough
    obtain ⟨tail, final⟩ := ih _ _ related leftNext rightNext
    exact ⟨congrArg₂ List.append head tail, final⟩

def copyChunkEvents (s : Arm64.State) : List InstructionObservation :=
  ((copyLoopEvents .word (copyCount s / 8) s ++ decodedEvents (copyGuard .word) (copyChunkWords s)) ++
    copyLoopEvents .byte (copyCount s % 8) (copyChunkRemainder s)) ++ decodedEvents (copyGuard .byte) (copyChunkBytes s)

private theorem copy_loop_event_count (w : CopyWidth) (n : Nat) (s : Arm64.State) :
    (copyLoopEvents w n s).length = ((copyGuard w ++ xorCode w ++ [copyRepeat w]).length) * n := by
  induction n generalizing s with
  | zero => simp only [copyLoopEvents, List.length_nil, Nat.mul_zero]
  | succ n ih => simp only [copyLoopEvents, List.length_append, decodedEvents_length, ih, Nat.mul_succ, Nat.add_comm]

theorem copy_chunk_event_bound (s : Arm64.State) (size : copyCount s ≤ 64) : (copyChunkEvents s).length ≤ 116 := by
  simp only [copyChunkEvents, List.length_append, decodedEvents_length, copy_loop_event_count]
  change 8 * (copyCount s / 8) + 2 + 7 * (copyCount s % 8) + 1 ≤ 116
  generalize copyCount s = n at size ⊢
  omega

set_option maxRecDepth 8192 in
theorem copy_chunk_native (base : BitVec 64) (s : Arm64.State) (access : CtrChunkAccess s)
    (pc : s.pc = CtrRoutine.xor.address base + 0x9c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (copyChunkEvents s) (runCopyChunk s) := by
  let words := copyChunkWords s
  let rest := copyChunkRemainder s
  let bytes := copyChunkBytes s
  have fullWords := copy_loop_native base .word (copyCount s / 8) s access.words pc live loaded
  obtain ⟨_, _, _, _, count, _, _, wordStatus, wordPC, _⟩ := copy_loop_effect .word (copyCount s / 8) s access.words
  have atGuard : words.pc = CtrRoutine.xor.address base + 0x9c#64 := wordPC.trans pc
  have wordLive : words.status = .Running := wordStatus.trans live
  have guard := copy_guard_native base .word words atGuard wordLive (fullWords.keeps_code loaded)
  have before := fullWords.append guard
  obtain ⟨_, _, _, restStatus, restPC⟩ := copy_guard_effect .word words
  have few : (words.readReg64 .x9).toNat < CopyWidth.word.bytes := by
    change copyCount words = copyCount s - 8 * (copyCount s / 8) at count
    change copyCount words < 8
    rw [count]
    omega
  have atBytes : rest.pc = CtrRoutine.xor.address base + 0xbc#64 := by
    change (runDecoded (copyGuard .word) words).pc = _
    rw [restPC, if_pos few, atGuard, BitVec.add_assoc]
    rfl
  obtain ⟨bytesAccess, _⟩ := copy_chunk_remainder_access s access
  have restLive : rest.status = .Running := restStatus.trans wordLive
  have fullBytes := copy_loop_native base .byte (copyCount s % 8) rest bytesAccess atBytes restLive (before.keeps_code loaded)
  have path := before.append fullBytes
  obtain ⟨_, _, _, _, _, _, _, byteStatus, bytePC, _⟩ :=
    copy_loop_effect .byte (copyCount s % 8) rest bytesAccess
  have atLast : bytes.pc = CtrRoutine.xor.address base + 0xbc#64 := bytePC.trans atBytes
  have done := copy_guard_native base .byte bytes atLast (byteStatus.trans restLive) (path.keeps_code loaded)
  exact path.append done

set_option maxRecDepth 8192 in
theorem copy_chunk_public (s t : Arm64.State) (same : CopyPublic s t) (left : CtrChunkAccess s) (right : CtrChunkAccess t) :
    copyChunkEvents s = copyChunkEvents t ∧ CopyPublic (runCopyChunk s) (runCopyChunk t) := by
  have sized : copyCount s = copyCount t := congrArg BitVec.toNat same.count
  have wordsRight := right.words
  rw [← sized] at wordsRight
  obtain ⟨wordEvents, words⟩ := copy_loop_public .word (copyCount s / 8) s t same left.words wordsRight
  have sameWords : CopyPublic (copyChunkWords s) (copyChunkWords t) := by
    simpa only [copyChunkWords, sized] using words
  have sameGuard (w : CopyWidth) {u v : Arm64.State} (equal : CopyPublic u v) :
      decodedEvents (copyGuard w) u = decodedEvents (copyGuard w) v := by
    rw [copy_guard_events, copy_guard_events, equal.pc, equal.sp, show copyCount u = copyCount v from congrArg BitVec.toNat equal.count]
  obtain ⟨leftBytes, _⟩ := copy_chunk_remainder_access s left
  obtain ⟨rightBytes, _⟩ := copy_chunk_remainder_access t right
  rw [← sized] at rightBytes
  have sameRest : CopyPublic (copyChunkRemainder s) (copyChunkRemainder t) := sameWords.guard
  obtain ⟨byteEvents, bytes⟩ := copy_loop_public .byte (copyCount s % 8) _ _ sameRest leftBytes rightBytes
  have sameBytes : CopyPublic (copyChunkBytes s) (copyChunkBytes t) := by
    simpa only [copyChunkBytes, sized] using bytes
  refine ⟨?_, sameBytes.guard⟩
  unfold copyChunkEvents
  rw [sameGuard .word sameWords, sameGuard .byte sameBytes, sized] at ⊢
  rw [sized] at wordEvents byteEvents
  rw [wordEvents, byteEvents]

end Crypto.AES128CTR.ARM64
