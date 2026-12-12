import Proofs.Ed25519PointDecode.ARM64Code
import Proofs.Ed25519PointEncode.ARM64FPCRCode
import Proofs.Ed25519Add.ARM64Replay
import Proofs.Ed25519Sub.ARM64Replay

namespace Crypto.Ed25519.PointDecode.ARM64

open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode
  scalarFPCRNeutral scalarOfFetch)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem decoderAllScalar (base : BitVec 64) : allFetchesScalar (program base) = true := by
  rw [allFetchesScalar_usesCode (program base) (program 0#64) rfl]
  decide +kernel

set_option maxRecDepth 16000 in
theorem addAllScalar (base : BitVec 64) :
    allFetchesScalar (Crypto.Ed25519.Add.ARM64.image base) = true := by
  rw [allFetchesScalar_usesCode (Crypto.Ed25519.Add.ARM64.image base)
    (Crypto.Ed25519.Add.ARM64.image 0#64) rfl]
  decide +kernel

set_option maxRecDepth 16000 in
theorem subtractAllScalar (base : BitVec 64) :
    allFetchesScalar (Crypto.Ed25519.Sub.ARM64.image base) = true := by
  rw [allFetchesScalar_usesCode (Crypto.Ed25519.Sub.ARM64.image base)
    (Crypto.Ed25519.Sub.ARM64.image 0#64) rfl]
  decide +kernel

theorem decoderScalarOfFetch {base pc : BitVec 64} {op : Arm64.Instr}
    (fetch : (program base).fetch pc = some op) : scalarFPCRNeutral op = true :=
  scalarOfFetch (decoderAllScalar base) fetch

end Crypto.Ed25519.PointDecode.ARM64
