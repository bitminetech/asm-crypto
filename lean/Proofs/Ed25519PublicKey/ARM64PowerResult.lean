import Proofs.Ed25519PublicKey.ARM64PowerReference

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (leave_caller)
open Crypto.X25519.Add (FieldElement Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords nthWord)
open Crypto.X25519.Invert (ProductChain exponent)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.Reference.SHA512Block (Word)

theorem readStoredWords (m : Arm64.Memory) (p : Word) (w : Words) :
    readWords (storeWords m p w) p = w := by
  have writes : storeWords m p w = writeWords m p (nthWord w) 4 := by
    simp [storeWords, writeWords, nthWord]
  have word (i : Fin 4) :
      (storeWords m p w).read64 (p + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    rw [writes]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have a : (storeWords m p w).read64 p = w.low := by simpa [nthWord] using word 0
  have b : (storeWords m p w).read64 (p + 8) = w.midLow := word 1
  have c : (storeWords m p w).read64 (p + 16) = w.midHigh := word 2
  have d : (storeWords m p w).read64 (p + 24) = w.high := word 3
  unfold readWords
  rw [a, b, c, d]

structure PowerCopyAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerOutput_memory (s : Arm64.State) (access : PowerCopyAccess s) :
    (runDecoded powerOutput s).mem = storeWords s.mem (s.readReg64 .x19) (readWords s.mem (s.sp + 32#64)) := by
  have aligned := access.aligned
  unfold Arm64.State.spAligned at aligned
  have a := access.read 0
  have b := access.read 1
  have c := access.read 2
  have d := access.read 3
  have e := access.write 0
  have f := access.write 1
  have g := access.write 2
  have h := access.write 3
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at a b c d e f g h
  simp (config := {decide := true}) [powerOutput, runDecoded, readWords, storeWords,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, aligned, a, b, c, d, e, f, g, h, BitVec.add_assoc]

structure PowerReturnMath (base : Word) (s : Arm64.State) : Prop where
  math : PowerMathPlacement base s (fieldAt s (s.readReg64 .x0))
  copy : PowerCopyAccess (powerFinished base s)
  destination : (powerFinished base s).readReg64 .x19 = s.readReg64 .x2
  aligned : (((powerCopied base s).sp + 64#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, (powerCopied base s).mem.canRead
    ((powerCopied base s).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

private theorem powerRestore_memory (s : Arm64.State)
    (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded powerRestore s).mem = s.mem := by
  unfold powerRestore
  rw [leave_caller s 64#12 aligned readable]
  rfl

private theorem powerCopy_field (s : Arm64.State) (access : PowerCopyAccess s) :
    fieldAt (runDecoded powerOutput s) (s.readReg64 .x19) = powerAccumulator s := by
  unfold powerAccumulator fieldAt
  rw [powerOutput_memory s access, readStoredWords]

private theorem powerEpilogue_field (s : Arm64.State) (p : Word)
    (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    fieldAt (runDecoded powerRestore s) p = fieldAt s p := by
  unfold fieldAt
  rw [powerRestore_memory s aligned readable]

attribute [local irreducible] powerPrefix runDecoded powerFinished powerCopied powerReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem powerEpilogue_frameField (copied : Arm64.State) (p : Word)
    (aligned : ((copied.sp + 64#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, copied.mem.canRead (copied.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    fieldAt (runDecoded powerRestore (powerStatusReady copied)) p = fieldAt copied p := by
  have frame := powerStatus_frame copied
  have alignedReady : (((powerStatusReady copied).sp + 64#64) &&& 15#64 == 0#64) = true := by
    rw [frame.1]
    exact aligned
  have readableReady (i : Fin 12) : (powerStatusReady copied).mem.canRead
      ((powerStatusReady copied).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame.1, frame.2.1]
    exact readable i
  exact (powerEpilogue_field (powerStatusReady copied) p alignedReady readableReady).trans
    (congrArg (fun mem => (readWords mem p).bytes) frame.2.1)

private theorem powerReturned_shape (base : Word) (s : Arm64.State) :
    powerReturned base s = runDecoded powerRestore (powerStatusReady (powerCopied base s)) := by
  unfold powerReturned
  rfl

private theorem returnedPower_field {base s} (input : PowerReturnMath base s) :
    fieldAt (powerReturned base s) (s.readReg64 .x2) = fieldAt (powerCopied base s) (s.readReg64 .x2) :=
  (congrArg (fun out => fieldAt out (s.readReg64 .x2)) (powerReturned_shape base s)).trans
    (powerEpilogue_frameField (powerCopied base s) _ input.aligned input.readable)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerReturned_reference {base s} (place : PowerPlacement base s) (input : PowerReturnMath base s) :
    ProductChain (fieldAt s (s.readReg64 .x0)) 255 exponent
      (fieldAt (powerReturned base s) (s.readReg64 .x2)) := by
  have refines := powerPrefix_reference base s _ place input.math 255 (by decide)
  have memory := returnedPower_field input
  have copied : fieldAt (powerCopied base s) ((powerFinished base s).readReg64 .x19) =
      powerAccumulator (powerFinished base s) := by
    unfold powerCopied
    exact powerCopy_field _ input.copy
  have output := memory.trans ((congrArg (fieldAt (powerCopied base s)) input.destination.symm).trans copied)
  have product : ProductChain (fieldAt s (s.readReg64 .x0)) 255 exponent
      (powerAccumulator (powerFinished base s)) := by
    unfold powerFinished
    exact refines
  exact Eq.mpr (congrArg (ProductChain (fieldAt s (s.readReg64 .x0)) 255 exponent) output) product

end Crypto.Ed25519.PublicKey.ARM64
