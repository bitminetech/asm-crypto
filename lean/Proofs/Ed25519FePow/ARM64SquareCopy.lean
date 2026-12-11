import Proofs.Ed25519FePow.ARM64Code
import Proofs.Ed25519FeMul.ARM64Result
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Ed25519.FeMul.ARM64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)

def squareCopy (s : State) := runDecoded powerSquareCopy s

structure CopyAccess (s : State) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem squareCopy_effect (s : State) (ready : CopyAccess s) :
    (squareCopy s).mem = storeWords s.mem (s.sp + 32#64) (readWords s.mem (s.sp + 64#64)) ∧
    (squareCopy s).sp = s.sp ∧ (squareCopy s).pc = s.pc + 16#64 ∧ (squareCopy s).status = s.status := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have aligned := ready.aligned
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [squareCopy, powerSquareCopy, runDecoded, readWords, storeWords,
    execInstWithSvc, execLdp, execStp, evalAddrMode, State.spAligned,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
    State.writeReg, State.writeReg64, State.readReg, State.advancePC, State.setMem,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized,
    aligned, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

theorem squareCopy_exact (s : State) (ready : CopyAccess s) :
    readWords (squareCopy s).mem ((squareCopy s).sp + 32#64) = readWords s.mem (s.sp + 64#64) := by
  obtain ⟨memory, stack, _, _⟩ := squareCopy_effect s ready
  rw [memory, stack]
  generalize readWords s.mem (s.sp + 64#64) = words
  have stored : storeWords s.mem (s.sp + 32#64) words =
      writeWords s.mem (s.sp + 32#64) (nthWord words) 4 := by
    simp [storeWords, writeWords, nthWord]
  rw [stored]
  have word (i : Fin 4) :
      (writeWords s.mem (s.sp + 32#64) (nthWord words) 4).read64
        (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) = nthWord words i.val :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  cases words
  simp [readWords, nthWord, BitVec.add_assoc] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

theorem squareCopy_outside (s : State) (ready : CopyAccess s)
    (p : BitVec 64) (away : 32 ≤ (p - (s.sp + 32#64)).toNat) :
    (squareCopy s).mem.cells p = s.mem.cells p := by
  rw [(squareCopy_effect s ready).1]
  have stored : storeWords s.mem (s.sp + 32#64) (readWords s.mem (s.sp + 64#64)) =
      writeWords s.mem (s.sp + 32#64) (nthWord (readWords s.mem (s.sp + 64#64))) 4 := by
    simp [storeWords, writeWords, nthWord]
  rw [stored]
  exact writeWords_outside _ _ _ _ _ away

theorem squareCopy_replays (base : BitVec 64) (s : State) (ready : CopyAccess s)
    (pc : s.pc = base + 124#64) (text : (powerProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, Replay (powerProgram base) s powerSquareCopy events (squareCopy s) :=
  fragment_replay power_decodes.2.2.2.2.2.2.2.2.1 pc text ((squareCopy_effect s ready).2.2.2.trans live)

end Crypto.Ed25519.FePow.ARM64
