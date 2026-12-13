import Proofs.Ed25519Verify.Generated.SailEd25519VerifyEntryDecode
import Proofs.Ed25519Verify.RISCV64Image
import Proofs.Ed25519PointDecode.RISCV64Code

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (decodeNative nativeInstruction)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 16384 in
theorem all_decode :
    image.all (fun bytes => (decodeNative bytes).any (fun op => op.width == bytes.size)) = true := by
  decide +kernel

theorem sail_decode (m : Machine) (profile : DecodeProfile m) (i : Nat)
    (bound : i < image.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative image m i := by
  apply ed25519verifyentryDecodeAtStarts m profile
  rw [← Option.some.inj ed25519verifyentryDecodeStartsComplete]
  exact List.mem_range.mpr bound

end Crypto.Ed25519.Verify.RISCV64
