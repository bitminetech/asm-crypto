import Proofs.Ed25519PointEncode.ARM64Code
import Proofs.Ed25519PointEncode.Reference
import Proofs.Ed25519FePow.ARM64FreshEntry

namespace Crypto.Ed25519.PointEncode.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def encodeXLimb (s : Arm64.State) := readWords s.mem s.sp
def encodeYLimb (s : Arm64.State) := readWords s.mem (s.sp + 32#64)
def encodedPointStored (s : Arm64.State) := runDecoded storeResult s

structure EncodeFinishAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  sign : s.mem.canRead s.sp 8 = true
  y : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8*i.val)) 8 = true
  output : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8*i.val)) 8 = true

structure EncodeFinishView (s out : Arm64.State) : Prop where
  memory : out.mem = storeWords s.mem (s.readReg64 .x19) (setSignBit (encodeXLimb s) (encodeYLimb s))
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  status : out.status = s.status
  resultStatus : out.readReg64 .x0 = s.readReg64 .x0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encodeFinish_effect (s : Arm64.State) (grant : EncodeFinishAccess s) :
    EncodeFinishView s (encodedPointStored s) := by
  have aligned := grant.aligned
  unfold Arm64.State.spAligned at aligned
  have y0 := grant.y ⟨0, by decide⟩
  have y1 := grant.y ⟨1, by decide⟩
  have y2 := grant.y ⟨2, by decide⟩
  have y3 := grant.y ⟨3, by decide⟩
  have w0 := grant.output ⟨0, by decide⟩
  have w1 := grant.output ⟨1, by decide⟩
  have w2 := grant.output ⟨2, by decide⟩
  have w3 := grant.output ⟨3, by decide⟩
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at y0 y1 y2 y3 w0 w1 w2 w3
  constructor <;>
    simp (config := {decide := true}) [encodedPointStored, storeResult, encodeXLimb, encodeYLimb, setSignBit,
      runDecoded, readWords, storeWords, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execStp,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
      Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, aligned, grant.sign, y0, y1, y2, y3, w0, w1, w2, w3,
      BitVec.add_assoc]

end Crypto.Ed25519.PointEncode.ARM64
