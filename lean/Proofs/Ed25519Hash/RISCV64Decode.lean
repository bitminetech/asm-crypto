import Proofs.RISCV64.Generated.SailEd25519HashDecode

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (decodeNative nativeInstruction)
open Crypto.RISCV64.SailPort

theorem sail_decode (m : Machine) (profile : DecodeProfile m) (index : Nat)
    (inside : index < unixImage.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative unixImage m index := by
  apply ed25519hashDecodeAtStarts m profile
  rw [← Option.some.inj ed25519hashDecodeStartsComplete]
  exact List.mem_range.mpr inside

end Crypto.Ed25519.Hash.RISCV64
