import Proofs.SHA512Block.ARM64SeedWrapper

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word initial hashSeed)

private theorem zeroMemory (s : Arm64.State) : (runDecoded seedStatusZero s).mem = s.mem := rfl

theorem wrapperReturned_memory (s : Arm64.State) (frame : SeedFrameReturn .wrapper s (wrapperReturning s)) :
    (wrapperReturned s).mem = (wrapperFinalized s).mem :=
  (seedFrame_leave .wrapper s _ frame).memory.trans (zeroMemory (wrapperFinalized s))

def wrapperPadStart (s : Arm64.State) := finalStarted (wrapperFinalEntry s)

structure SeedWrapperData (s : Arm64.State) (seed : Vector UInt8 32) : Prop where
  buffered : ∀ i : Fin 32, (wrapperPadStart s).mem.read8
    ((wrapperPadStart s).readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  iv : inputHash (finalBlockEntry (wrapperPadStart s)) = initial
  callerOutput : (wrapperFinalEntry s).readReg64 .x1 = s.readReg64 .x1

attribute [local irreducible] runDecoded oneBlockReturn emitDigest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapper_reference (base : Word) (s : Arm64.State) (seed : Vector UInt8 32)
    (placement : WrapperPlacement base s) (data : SeedWrapperData s seed) (i : Fin 64) :
    (wrapperReturned s).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  rw [wrapperReturned_memory s placement.finalFrame, ← data.callerOutput]
  exact seedFinal_reference (base + 384#64) (wrapperFinalEntry s) seed
    placement.finalize data.buffered data.iv i

end Crypto.SHA512Block.ARM64
