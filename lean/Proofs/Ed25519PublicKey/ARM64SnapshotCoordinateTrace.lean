import Proofs.Ed25519PublicKey.ARM64PointSnapshot
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation dataAccesses instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def snapshotEvents (pc sp source target : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, source, 8⟩, ⟨false, source + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨false, source + 16#64, 8⟩, ⟨false, source + 24#64, 8⟩]⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨true, target, 8⟩, ⟨true, target + 8#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, [⟨true, target + 16#64, 8⟩, ⟨true, target + 24#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem snapshotCoordinate_observations (s : Arm64.State) (src : Arm64.Reg) (so dst : Nat)
    (operand : src = .x1 ∨ src = .x2) (ready : CoordinateSnapshotGrant s src so dst) :
    decodedEvents (snapshotCoordinate src so dst) s =
      snapshotEvents s.pc s.sp (snapshotSrc s src so) (snapshotDst s dst) := by
  have ra := ready.read ⟨0, by decide⟩
  have rb := ready.read ⟨1, by decide⟩
  have rc := ready.read ⟨2, by decide⟩
  have rd := ready.read ⟨3, by decide⟩
  have wa := ready.write ⟨0, by decide⟩
  have wb := ready.write ⟨1, by decide⟩
  have wc := ready.write ⟨2, by decide⟩
  have wd := ready.write ⟨3, by decide⟩
  rcases operand with rfl | rfl <;>
    simp (config := {decide := true}) [snapshotSrc, snapshotDst, Arm64.State.readReg64, Arm64.RegFile.read,
      BitVec.add_assoc] at ra rb rc rd wa wb wc wd <;>
    simp (config := {decide := true}) [decodedEvents, snapshotEvents, instructionObservation, dataAccesses,
      snapshotCoordinate, snapshotSrc, snapshotDst, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, ra, rb, rc, rd, wa, wb, wc, wd, BitVec.add_assoc]

theorem snapshotCoordinate_tracePublic {s t : Arm64.State} (src : Arm64.Reg) (so dst : Nat)
    (operand : src = .x1 ∨ src = .x2)
    (left : CoordinateSnapshotGrant s src so dst) (right : CoordinateSnapshotGrant t src so dst)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (source : s.readReg64 src = t.readReg64 src)
    (target : s.readReg64 .x15 = t.readReg64 .x15) :
    decodedEvents (snapshotCoordinate src so dst) s = decodedEvents (snapshotCoordinate src so dst) t := by
  rw [snapshotCoordinate_observations s src so dst operand left,
    snapshotCoordinate_observations t src so dst operand right,
    snapshotSrc, snapshotDst, snapshotSrc, snapshotDst, pc, sp, source, target]

end Crypto.Ed25519.PublicKey.ARM64
