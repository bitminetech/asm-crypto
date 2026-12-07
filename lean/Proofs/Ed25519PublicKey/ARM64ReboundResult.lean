import Proofs.Ed25519PublicKey.ARM64ReboundEncoderReference
import Proofs.Ed25519PublicKey.ARM64ReboundMulReference
import Proofs.Ed25519PublicKey.ARM64SnapshotRead

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Ed25519.PublicKey (basePoint encode scalarMul pruneScalar)
open Crypto.Reference.SHA512Block (Word hashSeed)

private theorem pointOutputAddress (root : Word) : root - 224#64 = root - 288#64 + 64#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem reboundNative_reference {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (point : PointStart base s expanded seed) (memory : RootPointMemory base s expanded)
    (finished : ReboundMulFinish base s expanded)
    (baseSeparate : SnapshotSourceSeparate (mulPointers (rootMultiplyEntry expanded)) .x2 256)
    (baseValue : (pointAt (mulPointers (rootMultiplyEntry expanded))
      ((mulPointers (rootMultiplyEntry expanded)).readReg64 .x2)).point = basePoint)
    (coefficients : ∀ i < 256, CoefficientReads .addition
      (mulAddEntry (mulPrefix (rootMultiplyEntry expanded) i)))
    (entry : RootEncodeStart base s (mulReturned (rootMultiplyEntry expanded)))
    (power : RootPowerEntry base s (mulReturned (rootMultiplyEntry expanded)))
    (finish : RootPowerFinish base s (mulReturned (rootMultiplyEntry expanded)))
    (encoder : RootEncoderFinish base s (mulReturned (rootMultiplyEntry expanded)))
    (destination : (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))).readReg64 .x0 = s.readReg64 .x1) :
    let enc := rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))
    fieldAt (encodeReturned (base + 3792#64) enc) (s.readReg64 .x1) =
      encode (scalarMul basePoint 256 (pruneScalar (hashSeed seed))) := by
  let multiplied := mulReturned (rootMultiplyEntry expanded)
  let enc := rootEncodeEntry multiplied
  have source : enc.readReg64 .x1 = (rootMultiplyEntry expanded).readReg64 .x0 :=
    entry.source.trans ((pointOutputAddress s.sp).trans point.output.symm)
  have same := pointAt_of_cells enc multiplied (enc.readReg64 .x1)
    (fun i => congrArg (fun m : Arm64.Memory => m.cells (enc.readReg64 .x1 + BitVec.ofNat 64 i.val)) entry.memory)
  have inputs : (encodingPoint enc).point = scalarMul basePoint 256 (pruneScalar (hashSeed seed)) :=
    (congrArg Crypto.Ed25519.PublicKey.PointWords.point same).trans
      ((congrArg (fun p => (pointAt multiplied p).point) source).trans
        (reboundMul_reference point memory finished baseSeparate baseValue coefficients))
  exact (congrArg (fieldAt (encodeReturned (base + 3792#64) enc)) destination.symm).trans
    ((reboundEncoder_reference entry power finish encoder).trans (congrArg encode inputs))

end Crypto.Ed25519.PublicKey.ARM64.Rebound
