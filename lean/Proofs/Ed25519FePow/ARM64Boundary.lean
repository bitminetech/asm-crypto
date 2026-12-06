import Proofs.Ed25519FePow.ARM64Math
import Proofs.Ed25519PublicKey.ARM64PowerSeed

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Ed25519.PublicKey.ARM64
  (PowerCopyAccess PowerSeedAccess SnapshotFrameGrant fieldAt powerOutput_memory powerSeed_initial readStoredWords)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Poly1305.ARM64 (enter_caller leave_caller run_append)
open EthLib.Base.ByteOrder (ofLE)

def powerSaved (s : State) := runDecoded powerSave s
def powerEntered (s : State) := runDecoded powerSetup (powerSaved s)
def powerFinished (base : Word) (s : State) := powerLoop base (powerEntered s) 255
def powerCopied (s : State) := runDecoded powerOutput s
def powerReturned (s : State) := runDecoded powerRestore (powerCopied s)

theorem save_source (s : State) : (powerSaved s).readReg64 .x0 = s.readReg64 .x0 :=
  (decoded_register_frame (· == 0) powerSave s (by decide +kernel)).regs 0 (by decide)

theorem save_frame (s : State) (frame : SnapshotFrameGrant s) :
    (powerSaved s).sp = s.sp - 160#64 ∧ (powerSaved s).mem = frameMem s 96#64 := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, rfl⟩
  change s.sp - 96#64 - 64#64 = s.sp - 160#64
  rw [BitVec.sub_sub]
  rfl

theorem setup_initial (s : State) (grants : PowerSeedAccess s true) :
    ofLE (powerAccumulator (runDecoded powerSetup s)) = 1 ∧
      fieldAt (runDecoded powerSetup s) (runDecoded powerSetup s).sp = fieldAt s (s.readReg64 .x0) := by
  exact powerSeed_initial true s grants

private def zeroStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

private theorem zeroStatus_effect (s : State) :
    let out := runDecoded [zeroStatus] s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 := by
  simp (config := {decide := true}) [zeroStatus, runDecoded, execInstWithSvc, execMoveWide,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC, RegFile.read, RegFile.write]

theorem copy_frame (s : State) (grants : PowerCopyAccess s) :
    fieldAt (powerCopied s) (s.readReg64 .x19) = powerAccumulator s ∧
      (powerCopied s).readReg64 .x0 = 0#64 := by
  let oldCode := Crypto.Ed25519.PublicKey.ARM64.powerOutput
  let copied := runDecoded oldCode s
  have code : powerOutput = oldCode ++ [zeroStatus] := rfl
  have effect := zeroStatus_effect copied
  have mem : (powerCopied s).mem = copied.mem := by
    unfold powerCopied
    rw [code, run_append]
    exact effect.1
  refine ⟨?_, ?_⟩
  · unfold fieldAt powerAccumulator
    rw [mem, show copied.mem = _ from powerOutput_memory s grants, readStoredWords]
    rfl
  · unfold powerCopied
    rw [code, run_append]
    exact effect.2.2

theorem return_value (s : State) (copy : PowerCopyAccess s)
    (aligned : (((powerCopied s).sp + 64#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, (powerCopied s).mem.canRead
      ((powerCopied s).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    fieldAt (powerReturned s) (s.readReg64 .x19) = powerAccumulator s ∧
      (powerReturned s).readReg64 .x0 = 0#64 := by
  have copied := copy_frame s copy
  have frame := leave_caller (powerCopied s) 64#12 aligned readable
  have mem : (powerReturned s).mem = (powerCopied s).mem := by
    unfold powerReturned powerRestore
    rw [frame]
    rfl
  constructor
  · simpa only [fieldAt, mem] using copied.1
  · have keep := (decoded_register_frame (· == 0) powerRestore (powerCopied s) (by decide +kernel)).regs 0 (by decide)
    exact keep.trans copied.2

end Crypto.Ed25519.FePow.ARM64
