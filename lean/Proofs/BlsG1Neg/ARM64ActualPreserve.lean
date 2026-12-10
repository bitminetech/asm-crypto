import Proofs.BlsG1Neg.ARM64ActualGrants

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word wholePoint coordinate coordinate_valid coordinate_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_outside)

theorem Invocation.readable {base : Word} (c : Invocation base) {address : Word} {width : Nat}
    (before : c.cpu.mem.canRead address width = true) : (prepared c.cpu).mem.canRead address width = true := by
  have p := prefix_effect c.cpu c.prefixGrants
  have cap := capture_effect c.cpu c.stackAligned c.frameAligned c.prefixGrants.frameWrite
  rw [p.memory, p.stageMemory, p.secondMemory, p.firstMemory, cap.memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
    (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ before)))

theorem Invocation.writable {base : Word} (c : Invocation base) {address : Word} {width : Nat}
    (before : c.cpu.mem.canWrite address width = true) : (prepared c.cpu).mem.canWrite address width = true := by
  have p := prefix_effect c.cpu c.prefixGrants
  have cap := capture_effect c.cpu c.stackAligned c.frameAligned c.prefixGrants.frameWrite
  rw [p.memory, p.stageMemory, p.secondMemory, p.firstMemory, cap.memory, frameMem]
  simpa using before

set_option maxRecDepth 8192 in
theorem Invocation.prefixFrame {base : Word} (c : Invocation base) (address : Word)
    (outFrame : ¬(frameRegion c.cpu).Contains address)
    (outOutput : ¬(wholePoint (c.cpu.readReg64 .x1)).Contains address) :
    (prepared c.cpu).mem.cells address = c.cpu.mem.cells address := by
  have p := prefix_effect c.cpu c.prefixGrants
  have cap := capture_effect c.cpu c.stackAligned c.frameAligned c.prefixGrants.frameWrite
  have stage : ¬(stageRegion c.cpu).Contains address := fun h => outFrame (c.stageInside address h)
  have saved : ¬(savedRegion c.cpu).Contains address := fun h => outFrame (c.savedInside address h)
  have x : ¬(Crypto.BlsG1Neg.ARM64.coordinateRegion (c.cpu.readReg64 .x1) 0).Contains address :=
    fun h => outOutput (coordinate_inside c.outputValid 0 h)
  have z : ¬(Crypto.BlsG1Neg.ARM64.coordinateRegion (c.cpu.readReg64 .x1) 2).Contains address :=
    fun h => outOutput (coordinate_inside c.outputValid 2 h)
  rw [p.memory, p.stageMemory,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.stageValid _ stage), p.secondMemory]
  have hz := caller_outside_delta _ (coordinate_valid c.outputValid 2) address z
  simp only [Crypto.BlsG1Neg.ARM64.coordinateRegion, coordinate] at hz
  rw [writeWords_outside _ _ _ _ _ hz, p.firstMemory]
  have hx : 48 ≤ (address - c.cpu.readReg64 .x1).toNat := by
    simpa [Crypto.BlsG1Neg.ARM64.coordinateRegion, coordinate] using
      caller_outside_delta _ (coordinate_valid c.outputValid 0) address x
  rw [writeWords_outside _ _ _ _ _ hx, cap.memory, frameMem,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.savedValid _ saved)]

#print axioms Invocation.prefixFrame
end Crypto.BlsG1Neg.ARM64Actual
