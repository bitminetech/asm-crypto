import Proofs.Ed25519PublicKey.ARM64PointSnapshot

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Ed25519.PublicKey.ARM64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem snapshotCoordinate_effect (s : Arm64.State) (so dst : Nat) (ready : CoordinateSnapshotGrant s .x0 so dst) :
    CoordinateSnapshotView s (runDecoded (snapshotCoordinate .x0 so dst) s) .x0 so dst := by
  have ra := ready.read ⟨0, by decide⟩
  have rb := ready.read ⟨1, by decide⟩
  have rc := ready.read ⟨2, by decide⟩
  have rd := ready.read ⟨3, by decide⟩
  have wa := ready.write ⟨0, by decide⟩
  have wb := ready.write ⟨1, by decide⟩
  have wc := ready.write ⟨2, by decide⟩
  have wd := ready.write ⟨3, by decide⟩
  simp (config := {decide := true}) [snapshotSrc, snapshotDst, Arm64.State.readReg64, Arm64.RegFile.read,
      BitVec.add_assoc] at ra rb rc rd wa wb wc wd <;>
    constructor <;>
    simp (config := {decide := true}) [snapshotCoordinate, snapshotSrc, snapshotDst, copiedCoordinate,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      ra, rb, rc, rd, wa, wb, wc, wd, BitVec.add_assoc]

end Crypto.Ed25519.Expand.ARM64
