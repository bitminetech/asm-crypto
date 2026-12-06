import Proofs.SHA512Block.ARM64SeedFinal

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.Reference.SHA512Block (initial seedBlock hashSeed compress)

private theorem seedCall_segments (s : Arm64.State) :
    runDecoded [compressionBL] (runDecoded compressionArgs s) = runDecoded seedCallCode s := rfl

private theorem finalBlockEntry_asCall (s : Arm64.State) :
    finalBlockEntry s = runDecoded seedCallCode (finalPadLength s) := seedCall_segments (finalPadLength s)

private theorem initialize_memory (s : Arm64.State) : (runDecoded digestInitialize s).mem = s.mem := rfl

private theorem finalEmitStart_memory (s : Arm64.State) :
    (finalEmitStart s).mem = (finalBlockReturned s).mem := initialize_memory (finalBlockReturned s)

private theorem finalReturned_memory (s ready : Arm64.State)
    (epilogue : SeedFrameReturn .finalize s (finalReturning ready)) :
    (finalReturned ready).mem = ready.mem :=
  (seedFrame_leave .finalize s _ epilogue).memory.trans (show (finalReturning ready).mem = ready.mem from rfl)

theorem finalBlockEntry_block (s : Arm64.State) (seed : Vector UInt8 32) (pad : SeedPadPlacement s)
    (copied : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    initialBlock (finalBlockEntry s) = seedBlock seed := by
  apply preparedBlock_reference
  intro i
  have call := seedCall_effect (finalPadLength s)
  rw [finalBlockEntry_asCall, call.memory, call.buffer, (finalPadLength_pointers s pad).2.2]
  exact finalPadLength_bytes s seed pad copied i

private theorem seedCall_keeps_pointers (s : Arm64.State) (r : BitVec 5)
    (one : r = 19#5 ∨ r = 20#5) :
    (runDecoded seedCallCode s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rcases one with rfl | rfl <;>
    simp (config := {decide := true}) [seedCallCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem finalEmitStart_pointers (s : Arm64.State) (pad : SeedPadPlacement s)
    (input : OneBlockInput (finalBlockEntry s)) :
    (finalEmitStart s).readReg64 .x19 = hashAddress (finalBlockEntry s) ∧
    (finalEmitStart s).readReg64 .x20 = s.readReg64 .x20 := by
  let padded := finalPadLength s
  let callee := finalBlockEntry s
  let back := finalBlockReturned s
  have call := seedCall_effect padded
  have compress := runOneBlock_result callee input
  have digest := decoded_register_frame nativeSaved digestInitialize back (by decide +kernel)
  have keep (r : BitVec 5) (good : nativeSaved r.toNat = true) (ptr : r = 19#5 ∨ r = 20#5) :
      (finalEmitStart s).readReg64 (.gpr r) = padded.readReg64 (.gpr r) := by
    have init := digest.regs r good
    have keepCtx := compress.kept.regs r good
    have linked : callee.readReg64 (.gpr r) = padded.readReg64 (.gpr r) := by
      rw [show callee = _ from finalBlockEntry_asCall s]
      exact seedCall_keeps_pointers padded r ptr
    exact init.trans (keepCtx.trans linked)
  have ptr : hashAddress callee = padded.readReg64 .x19 := by
    rw [hashAddress, show callee = _ from finalBlockEntry_asCall s]
    exact call.context
  refine ⟨(keep 19#5 (by decide) (by decide)).trans ptr.symm, ?_⟩
  exact (keep 20#5 (by decide) (by decide)).trans (finalPadLength_pointers s pad).2.1

attribute [local irreducible] runDecoded oneBlockReturn emitDigest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seedFinal_reference (base : BitVec 64) (s : Arm64.State) (seed : Vector UInt8 32)
    (placement : SeedFinalPlacement base s)
    (copied : ∀ i : Fin 32, (finalStarted s).mem.read8
      ((finalStarted s).readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (iv : inputHash (finalBlockEntry (finalStarted s)) = initial)
    (i : Fin 64) :
    (seedFinalReturned s).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  let started := finalStarted s
  let call := finalBlockEntry started
  let output := finalEmitStart started
  have pointers := finalEmitStart_pointers started placement.body.padding placement.body.words
  have ctx := pointers.1
  have dst := pointers.2.trans (finalStart_effect s placement.prologue).2.1
  have input := finalBlockEntry_block started seed placement.body.padding copied
  have out := runOneBlock_result call placement.body.words
  have bytes := emitDigest_reference output placement.body.digest (compress (seedBlock seed) initial)
    (fun j => by
      rw [show output.mem = (finalBlockReturned started).mem from finalEmitStart_memory started,
        show output.readReg64 .x19 = hashAddress call from ctx]
      have word := out.digest j
      rw [show initialBlock call = seedBlock seed from input, show inputHash call = initial from iv] at word
      exact word) i
  rw [show (seedFinalReturned s).mem = (finalEmitted started).mem from
    finalReturned_memory s (finalEmitted started) placement.epilogue]
  rw [show s.readReg64 .x1 = output.readReg64 .x20 from dst.symm]
  exact bytes

end Crypto.SHA512Block.ARM64
