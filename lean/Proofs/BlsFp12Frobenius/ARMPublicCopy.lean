import Proofs.BlsFp12Frobenius.ARMPublicControls

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)

def pairEvents (pc sp src dst : Word) (off : Nat) : List InstructionObservation :=
  let src := src + BitVec.ofNat 64 off
  let dst := dst + BitVec.ofNat 64 off
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem offset_pair_events (s : Arm64.State) (offset : Nat)
    (readLo : s.mem.canRead (source s + BitVec.ofNat 64 offset) 8 = true)
    (readHi : s.mem.canRead (source s + BitVec.ofNat 64 offset + 8#64) 8 = true)
    (writeLo : s.mem.canWrite (target s + BitVec.ofNat 64 offset) 8 = true)
    (writeHi : s.mem.canWrite (target s + BitVec.ofNat 64 offset + 8#64) 8 = true) :
    decodedEvents (loadPair offset) s = pairEvents s.pc s.sp (source s) (target s) offset := by
  simp (config := {decide := true}) [source, target, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
    at readLo readHi writeLo writeHi
  simp (config := {decide := true}) [loadPair, source, target, pairEvents, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    BitVec.add_assoc, readLo, readHi, writeLo, writeHi]

def copyEvents (pc sp src dst : Word) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => copyEvents pc sp src dst n ++ pairEvents (pc + BitVec.ofNat 64 (8*n)) sp src dst (16*n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem copy_footprint (s : Arm64.State)
    (sourceFit : (copiedRegion (source s) 6).Valid) (targetFit : (copiedRegion (target s) 6).Valid)
    (apart : (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6))
    (readable : ∀ i : Fin 6, s.mem.canRead (source s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 6, s.mem.canWrite (target s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ 3) :
    decodedEvents (pairs n) s = copyEvents s.pc s.sp (source s) (target s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runDecoded (pairs n) s
    have before := copy_frames s sourceFit targetFit apart readable writable n (by omega)
    have read (i : Fin 6) : mid.mem.canRead (source s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [before.memory]
      exact writeWords_canRead _ _ _ _ _ _ (readable i)
    have write (i : Fin 6) : mid.mem.canWrite (target s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [before.memory, writeWords_canWrite]
      exact writable i
    have lowOff : 8*(2*n) = 16*n := by omega
    have highOff : 8*(2*n+1) = 16*n+8 := by omega
    have low : 2*n < 6 := by omega
    have high : 2*n+1 < 6 := by omega
    have a := read ⟨2*n, low⟩
    have b := read ⟨2*n+1, high⟩
    have c := write ⟨2*n, low⟩
    have d := write ⟨2*n+1, high⟩
    simp only [lowOff, highOff, BitVec.ofNat_add, ← BitVec.add_assoc] at a b c d
    have events := offset_pair_events mid (16*n) (before.source.symm ▸ a) (before.source.symm ▸ b)
      (before.target.symm ▸ c) (before.target.symm ▸ d)
    rw [pairs, decodedEvents_append, ih (by omega), events, before.pc, before.sp, before.source, before.target, copyEvents]
    have advance : 4 * (2 * n) = 8 * n := by omega
    rw [advance]

end Crypto.BlsFp12Frobenius.ARM64
