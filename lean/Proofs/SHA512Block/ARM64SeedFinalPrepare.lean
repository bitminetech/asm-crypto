import Proofs.SHA512Block.ARM64FinalReplay
import Proofs.SHA512Block.ARM64SeedPreparedBytes

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def finalPadSkipped (s : Arm64.State) := runDecoded seedSkipCode (finalPadRun s)
def finalPadLength (s : Arm64.State) := seedLengthRun (finalPadSkipped s)

structure SeedPadPlacement (s : Arm64.State) : Prop where
  marker : SeedMarkerGrants s
  zero : ∀ i, 33 ≤ i → i < 128 → (markerRun s).mem.canWrite
    ((markerRun s).readReg64 .x21 + BitVec.ofNat 64 i) 1 = true
  length : SeedLengthGrants (finalPadSkipped s)

structure PadControl (s out : Arm64.State) : Prop where
  count : out.readReg64 .x9 = 32#64
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  context : out.readReg64 .x19 = s.readReg64 .x19
  output : out.readReg64 .x20 = s.readReg64 .x20
  live : out.status = s.status

theorem padControl (s : Arm64.State) (inv : SeedPadPlacement s) : PadControl s (finalPadRun s) := by
  let marked := markerRun s
  let padded := seedZeroPrefix marked 95
  have first := seedMarker_effect s inv.marker
  have loop := seedZeroPrefix_effect marked first.cursor inv.zero 95 (by decide)
  have finish := zeroTest_effect padded ⟨128, by decide⟩ loop.cursor
  have r (which : Arm64.Reg) : (finalPadRun s).readReg64 which = padded.readReg64 which := by
    change (runDecoded zeroTestCode padded).readReg64 which = padded.readReg64 which
    cases which <;> simp [Arm64.State.readReg64, finish.stack, finish.regs]
  exact ⟨(r .x9).trans (loop.count.trans first.count), (r .x21).trans (loop.buffer.trans first.buffer),
    (r .x19).trans (loop.context.trans first.context), (r .x20).trans (loop.target.trans first.output),
    finish.status.trans (loop.status.trans first.status)⟩

private theorem marker_checked : checkStraightLine seedFinalProgram 40 seedMarkerCode = true := by decide +kernel
private theorem length_checked : checkStraightLine seedFinalProgram 128 seedLengthCode = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finalPadLength_replays (base : Word) (s : Arm64.State) (inv : SeedPadPlacement s)
    (pc : s.pc = base + 40#64) (loaded : (seedFinalProgram base).CodeLoaded s.mem)
    (running : s.status = .Running) : FinalPath base s (finalPadLength s) ∧ (finalPadLength s).pc = base + 152#64 := by
  have marker := seedMarker_effect s inv.marker
  have start := FinalPath.fragment marker_checked pc loaded (marker.status.trans running)
  have zeroPC : (markerRun s).pc = base + 60#64 := by
    rw [show (markerRun s).pc = _ from marker.pc, pc, BitVec.add_assoc]
    rfl
  have padded := zeroSeedBuffer_replays base (markerRun s) zeroPC (start.keepCode loaded)
    (marker.status.trans running) marker.cursor inv.zero
  have through := start.trans padded.1
  have control := padControl s inv
  have skip := seedSkip_effect (finalPadRun s) control.count
  have short := FinalPath.fragment seedCompressionCall_decodes.1 padded.2 (through.keepCode loaded)
    (skip.status.trans (control.live.trans running))
  have throughSkip := through.trans short
  have lengthPC : (finalPadSkipped s).pc = base + 128#64 := by
    rw [show (finalPadSkipped s).pc = _ from skip.pc, show (finalPadRun s).pc = _ from padded.2, BitVec.add_assoc]
    rfl
  have value := seedLength_effect (finalPadSkipped s) inv.length
  have status : (finalPadLength s).status = .Running := value.status.trans (skip.status.trans (control.live.trans running))
  have length := FinalPath.fragment length_checked lengthPC (throughSkip.keepCode loaded) status
  refine ⟨throughSkip.trans length, ?_⟩
  rw [show (finalPadLength s).pc = _ from value.pc, lengthPC, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem finalPadLength_bytes (s : Arm64.State) (seed : Vector UInt8 32) (inv : SeedPadPlacement s)
    (copied : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    ∀ i : Fin 128, (finalPadLength s).mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) =
      (paddedSeed seed)[i.val].toBitVec := by
  have control := padControl s inv
  have skipped := seedSkip_effect (finalPadRun s) control.count
  have buffer : (finalPadSkipped s).readReg64 .x21 = s.readReg64 .x21 := skipped.buffer.trans control.buffer
  intro i
  rw [← buffer]
  apply finalLength_bytes _ _ inv.length _ i
  intro j
  rw [show (finalPadSkipped s).mem = _ from skipped.memory, buffer]
  exact finalPad_bytes s seed inv.marker copied inv.zero j

set_option maxRecDepth 8192 in
theorem finalPadLength_pointers (s : Arm64.State) (inv : SeedPadPlacement s) :
    (finalPadLength s).readReg64 .x19 = s.readReg64 .x19 ∧
    (finalPadLength s).readReg64 .x20 = s.readReg64 .x20 ∧
    (finalPadLength s).readReg64 .x21 = s.readReg64 .x21 := by
  have control := padControl s inv
  have skipped := seedSkip_effect (finalPadRun s) control.count
  have length := seedLength_effect (finalPadSkipped s) inv.length
  exact ⟨length.context.trans (skipped.context.trans control.context),
    length.output.trans (skipped.output.trans control.output),
    length.buffer.trans (skipped.buffer.trans control.buffer)⟩

end Crypto.SHA512Block.ARM64
