import Proofs.Ed25519PublicKey.SailEd25519PublicKeySaveDecode
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyExpandDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64

def publicKeySaved (s : CPU) := execute publicKeySaveCode s
def publicKeyExpandEntry (s : CPU) := execute publicKeyExpandCall (publicKeySaved s)

theorem publicKeySave_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeySaveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeySaveImage m n := by
  apply ed25519publickeysaveDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeysaveDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem publicKeyExpand_decode (m : RegisterMachine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyExpandImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyExpandImage m n := by
  apply ed25519publickeyexpandDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyexpandDecodeStartsComplete]
  exact List.mem_range.mpr bound

end Crypto.Ed25519.PublicKey.RISCV64
