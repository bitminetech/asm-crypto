import Proofs.AES128CTR.ARM64XorChunk
import Proofs.AES128CTR.ARM64Linked

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ChaCha20.ARM64 (CopyWidth)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)

def copyGuardOffset : CopyWidth → Nat
  | .word => 0x9c
  | .byte => 0xbc

set_option maxRecDepth 8192 in
theorem copy_replay_bound (width : CopyWidth) :
    checkStraightLine (routineImage ctrXorInstructions) (copyGuardOffset width) (copyGuard width) = true ∧
    checkStraightLine (routineImage ctrXorInstructions) (xorOffset width) (xorCode width ++ [copyRepeat width]) = true := by
  cases width <;> decide +kernel

private theorem copy_step_decoded (width : CopyWidth) (s : Arm64.State) :
    runCopyStep width s = runDecoded (xorCode width ++ [copyRepeat width]) (runDecoded (copyGuard width) s) := by
  unfold runCopyStep
  rw [List.append_assoc, run_append]

attribute [local irreducible] runDecoded runCopyStep

private theorem copy_guard_replay (base : BitVec 64) (width : CopyWidth) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (copyGuardOffset width))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runDecoded (copyGuard width) s) :=
  native_fragment (routine := .xor) (copy_replay_bound width).1 pc loaded
    ((copy_guard_effect width s).2.2.2.1.trans live)

private theorem copy_step_replay (base : BitVec 64) (width : CopyWidth) (s : Arm64.State)
    (grants : XorGrants width s) (enough : width.bytes ≤ copyCount s)
    (pc : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (copyGuardOffset width))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runCopyStep width s) := by
  let admitted := runDecoded (copyGuard width) s
  obtain ⟨head, front⟩ := copy_guard_replay base width s pc live loaded
  have enter : admitted.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (xorOffset width) := by
    change (runDecoded (copyGuard width) s).pc = _
    have admittedCount : ¬ (s.readReg64 .x9).toNat < width.bytes := Nat.not_lt.mpr enough
    rw [(copy_guard_effect width s).2.2.2.2, if_neg admittedCount, pc, BitVec.add_assoc]
    cases width <;> rfl
  have running : (runCopyStep width s).status = .Running :=
    (copy_step_effect width s grants enough).2.2.2.2.2.2.2.1.trans live
  rw [copy_step_decoded] at running ⊢
  obtain ⟨tail, body⟩ := native_fragment (routine := .xor) (copy_replay_bound width).2 enter
    (front.keeps_code loaded) running
  exact ⟨head ++ tail, front.append body⟩

theorem copy_loop_replay (base : BitVec 64) (width : CopyWidth) (n : Nat) (s : Arm64.State)
    (access : CtrCopyAccess width n s)
    (pc : s.pc = CtrRoutine.xor.address base + BitVec.ofNat 64 (copyGuardOffset width))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runCopy width n s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil _ live⟩
  | succ n ih =>
    let next := runCopyStep width s
    obtain ⟨grants, enough, _, nextAccess⟩ := copy_step_access width n s access
    obtain ⟨head, front⟩ := copy_step_replay base width s grants enough pc live loaded
    obtain ⟨_, _, _, _, _, _, _, status, cursor, _⟩ := copy_step_effect width s grants enough
    obtain ⟨tail, last⟩ := ih next nextAccess (cursor.trans pc) (status.trans live) (front.keeps_code loaded)
    exact ⟨head ++ tail, front.append last⟩

theorem copy_chunk_replay (base : BitVec 64) (s : Arm64.State) (access : CtrChunkAccess s)
    (pc : s.pc = CtrRoutine.xor.address base + 0x9c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runCopyChunk s) := by
  let words := copyChunkWords s
  let rest := copyChunkRemainder s
  let bytes := copyChunkBytes s
  obtain ⟨head, fullWords⟩ := copy_loop_replay base .word (copyCount s / 8) s access.words pc live loaded
  obtain ⟨_, _, _, _, count, _, _, wordStatus, wordPC, _⟩ := copy_loop_effect .word (copyCount s / 8) s access.words
  have atGuard : words.pc = CtrRoutine.xor.address base + 0x9c#64 := wordPC.trans pc
  have wordLive : words.status = .Running := wordStatus.trans live
  obtain ⟨selectEvents, guard⟩ := copy_guard_replay base .word words atGuard wordLive (fullWords.keeps_code loaded)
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
  obtain ⟨byteEvents, fullBytes⟩ := copy_loop_replay base .byte (copyCount s % 8) rest bytesAccess atBytes restLive
    (before.keeps_code loaded)
  have path := before.append fullBytes
  obtain ⟨_, _, _, _, _, _, _, byteStatus, bytePC, _⟩ :=
    copy_loop_effect .byte (copyCount s % 8) rest bytesAccess
  have atLast : bytes.pc = CtrRoutine.xor.address base + 0xbc#64 := bytePC.trans atBytes
  obtain ⟨tail, done⟩ := copy_guard_replay base .byte bytes atLast (byteStatus.trans restLive) (path.keeps_code loaded)
  exact ⟨((head ++ selectEvents) ++ byteEvents) ++ tail, path.append done⟩

end Crypto.AES128CTR.ARM64
