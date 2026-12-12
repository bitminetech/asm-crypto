import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (decodeNative nativeInstruction)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 16384 in
theorem decoder_supported :
    instructions.all (fun bytes => (decodeNative bytes).any (fun op => op.width == bytes.size)) = true := by
  decide +kernel

theorem sail_decode (m : Machine) (profile : DecodeProfile m) (i : Nat) (bound : i < instructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative instructions m i := by
  apply ed25519pointdecodeDecodeAtStarts m profile
  have starts := Option.some.inj ed25519pointdecodeDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr bound

end Crypto.Ed25519.PointDecode.RISCV64
