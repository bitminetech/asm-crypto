import Proofs.Ed25519ScalarReduce.ARMCode
import Proofs.Ed25519PublicKey.ARM64PointSnapshot

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64
  (CoordinateSnapshotGrant copiedCoordinate snapshotCoordinate snapshotSrc snapshotDst)

def copySource (s : Arm64.State) (off : Nat) := snapshotSrc s .x0 off
def copyTarget (s : Arm64.State) (off : Nat) := snapshotDst s off

structure CopyBlockResult (s out : Arm64.State) (off : Nat) : Prop where
  memory : out.mem = copiedCoordinate s (copySource s off) (copyTarget s off)
  input : out.readReg64 .x0 = s.readReg64 .x0
  output : out.readReg64 .x19 = s.readReg64 .x19
  modulus : out.readReg64 .x20 = s.readReg64 .x20
  locals : out.readReg64 .x15 = s.readReg64 .x15
  sp : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  status : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem copyBlock_effect (s : Arm64.State) (off : Nat)
    (grants : CoordinateSnapshotGrant s .x0 off off) :
    CopyBlockResult s (runDecoded (copyBlock (BitVec.ofNat 12 off)) s) off := by
  change CopyBlockResult s (runDecoded (snapshotCoordinate .x0 off off) s) off
  have ra := grants.read ⟨0, by decide⟩
  have rb := grants.read ⟨1, by decide⟩
  have rc := grants.read ⟨2, by decide⟩
  have rd := grants.read ⟨3, by decide⟩
  have wa := grants.write ⟨0, by decide⟩
  have wb := grants.write ⟨1, by decide⟩
  have wc := grants.write ⟨2, by decide⟩
  have wd := grants.write ⟨3, by decide⟩
  simp (config := {decide := true}) [snapshotSrc, snapshotDst, Arm64.State.readReg64,
    Arm64.RegFile.read, BitVec.add_assoc] at ra rb rc rd wa wb wc wd
  constructor <;>
    simp (config := {decide := true}) [snapshotCoordinate, copySource, copyTarget, snapshotSrc,
      snapshotDst, copiedCoordinate, runDecoded, Arm64.execInstWithSvc, Arm64.execLdp,
      Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, ra, rb, rc, rd, wa, wb, wc, wd, BitVec.add_assoc]

end Crypto.Ed25519.ScalarReduce.ARM64
