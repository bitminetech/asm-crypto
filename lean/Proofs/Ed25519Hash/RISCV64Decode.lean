import Proofs.RISCV64.Generated.SailEd25519HashDecode

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (decodeNative nativeInstruction NativeOp)
open Crypto.RISCV64.SailPort

theorem sail_decode (m : Machine) (profile : DecodeProfile m) (index : Nat)
    (inside : index < unixImage.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative unixImage m index := by
  apply ed25519hashDecodeAtStarts m profile
  rw [← Option.some.inj ed25519hashDecodeStartsComplete]
  exact List.mem_range.mpr inside

def shaBaseOffset : BitVec 64 := -4064#64

private def shaCall (offset : BitVec 64) : NativeOp :=
  .core (.core (.core (.core (.core (.jal 1#5 offset)))))

theorem call_sites :
    decodeNative unixImage[30]! = some (shaCall (shaBaseOffset + 96#64 - 66#64)) ∧
    decodeNative unixImage[33]! = some (shaCall (shaBaseOffset + 176#64 - 74#64)) ∧
    decodeNative unixImage[36]! = some (shaCall (shaBaseOffset + 176#64 - 82#64)) ∧
    decodeNative unixImage[39]! = some (shaCall (shaBaseOffset + 464#64 - 90#64)) := by
  decide +kernel

end Crypto.Ed25519.Hash.RISCV64
