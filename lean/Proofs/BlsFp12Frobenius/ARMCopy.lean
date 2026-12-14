import Proofs.BlsFp12Frobenius.ARMAddresses
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside
  read64_eq_of_cells)

def source (s : Arm64.State) : Word := s.readReg64 .x10
def target (s : Arm64.State) : Word := s.readReg64 .x11
def copyWord (s : Arm64.State) (index : Nat) := s.mem.read64 (source s + BitVec.ofNat 64 (8*index))

structure PairCopied (s t : Arm64.State) (offset : Word) : Prop where
  memory : t.mem = (s.mem.write64 (target s + offset) (s.mem.read64 (source s + offset))).write64
    (target s + offset + 8#64) (s.mem.read64 (source s + offset + 8#64))
  source : source t = source s
  target : target t = target s
  pc : t.pc = s.pc + 8#64
  sp : t.sp = s.sp
  live : t.status = s.status

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem offset_pair (s : Arm64.State) (offset : Nat)
    (readLo : s.mem.canRead (source s + BitVec.ofNat 64 offset) 8 = true)
    (readHi : s.mem.canRead (source s + BitVec.ofNat 64 offset + 8#64) 8 = true)
    (writeLo : s.mem.canWrite (target s + BitVec.ofNat 64 offset) 8 = true)
    (writeHi : s.mem.canWrite (target s + BitVec.ofNat 64 offset + 8#64) 8 = true) :
    PairCopied s (runDecoded (loadPair offset) s) (BitVec.ofNat 64 offset) := by
  simp (config := {decide := true}) [source, target, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at readLo readHi writeLo writeHi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [loadPair, source, target, runDecoded, Arm64.execInstWithSvc,
      Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      BitVec.add_assoc, readLo, readHi, writeLo, writeHi]

structure Copied (s t : Arm64.State) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (target s) (copyWord s) n
  source : source t = source s
  target : target t = target s
  pc : t.pc = s.pc + BitVec.ofNat 64 (4*n)
  sp : t.sp = s.sp
  live : t.status = s.status

def pairs : Nat → List Arm64.Instr
  | 0 => []
  | n+1 => pairs n ++ loadPair (16*n)

theorem copy_pairs : copy = pairs 3 := rfl

theorem copy_frames (s : Arm64.State)
    (sourceFit : (copiedRegion (source s) 6).Valid) (targetFit : (copiedRegion (target s) 6).Valid)
    (separate : (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6))
    (readable : ∀ i : Fin 6, s.mem.canRead (source s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 6, s.mem.canWrite (target s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ 3) : Copied s (runDecoded (pairs n) s) (2*n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, (BitVec.add_zero _).symm, rfl, rfl⟩
  | succ n ih =>
    let m := runDecoded (pairs n) s
    have before := ih (by omega)
    have low : 2*n < 6 := by omega
    have high : 2*n+1 < 6 := by omega
    have loOff : 8*(2*n) = 16*n := by omega
    have hiOff : 8*(2*n+1) = 16*n+8 := by omega
    have read (i : Fin 6) : m.mem.canRead (source s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [before.memory]
      exact writeWords_canRead _ _ _ _ _ _ (readable i)
    have write (i : Fin 6) : m.mem.canWrite (target s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [before.memory, writeWords_canWrite]
      exact writable i
    have same (i : Fin 6) : m.mem.read64 (source s + BitVec.ofNat 64 (8 * i.val)) = copyWord s i.val := by
      apply read64_eq_of_cells
      intro j
      rw [before.memory, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply writeWords_outside
      have sourceByte := caller_region_contains_offset _ sourceFit (8 * i.val+j.val)
        (by change _ < 48; have := i.isLt; have := j.isLt; omega)
      have away : ¬(copiedRegion (target s) 6).Contains (source s + BitVec.ofNat 64 (8 * i.val + j.val)) :=
        fun overlaps => separate _ ⟨overlaps, sourceByte⟩
      exact Nat.le_trans (show 8 * (2*n) ≤ 8 * 6 by omega)
        (caller_outside_delta _ targetFit _ away)
    have a := read ⟨2*n, low⟩
    have b := read ⟨2*n+1, high⟩
    have c := write ⟨2*n, low⟩
    have d := write ⟨2*n+1, high⟩
    simp only [loOff, hiOff, BitVec.ofNat_add, ← BitVec.add_assoc] at a b c d
    have next := offset_pair m (16*n)
      (before.source.symm ▸ a) (before.source.symm ▸ b) (before.target.symm ▸ c) (before.target.symm ▸ d)
    rw [pairs, run_append]
    refine ⟨?_, next.source.trans before.source, next.target.trans before.target, ?_, next.sp.trans before.sp,
      next.live.trans before.live⟩
    · have l := same ⟨2*n, low⟩
      have h := same ⟨2*n+1, high⟩
      change m.mem.read64 (source s + BitVec.ofNat 64 (8*(2*n))) = copyWord s (2*n) at l
      change m.mem.read64 (source s + BitVec.ofNat 64 (8*(2*n+1))) = copyWord s (2*n+1) at h
      rw [next.memory, before.source, before.target, ← loOff]
      have hiAddress (p : Word) : p + BitVec.ofNat 64 (8*(2*n)) + 8#64 =
          p + BitVec.ofNat 64 (8*(2*n+1)) := by
        rw [hiOff, ← loOff, BitVec.ofNat_add, BitVec.add_assoc]
      rw [hiAddress, hiAddress, l, h, before.memory,
        show 2 * (n + 1) = (2*n+1)+1 by omega, writeWords, writeWords]
    · rw [next.pc, before.pc, BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      congr 2

end Crypto.BlsFp12Frobenius.ARM64
