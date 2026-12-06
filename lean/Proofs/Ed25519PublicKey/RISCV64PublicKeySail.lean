import Proofs.Ed25519PublicKey.RISCV64ExpandExecution
import Proofs.Ed25519PublicKey.RISCV64PointMulSail
import Proofs.Ed25519PublicKey.RISCV64EncodeSail
import Proofs.Ed25519PublicKey.SailEd25519PublicKeySaveDecode
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyExpandDecode
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyMultiplyDecode
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyEncodeDecode
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

def publicKeySaved (s : CPU) := execute publicKeySaveCode s
def publicKeyExpandEntry (s : CPU) := execute publicKeyExpandCall (publicKeySaved s)
def publicKeyExpanded (s : CPU) := expandReturned (publicKeyExpandEntry s)
def publicKeyMultiplyEntry (s : CPU) := execute publicKeyMultiplyCall (publicKeyExpanded s)
def publicKeyMultiplied (s : CPU) := mulReturned (publicKeyMultiplyEntry s)
def publicKeyEncodeEntry (s : CPU) := execute publicKeyEncodeCall (publicKeyMultiplied s)
def publicKeyEncoded (s : CPU) := encodeReturned (publicKeyEncodeEntry s)
def publicKeyReturned (s : CPU) := execute publicKeyReturnCode (publicKeyEncoded s)

theorem publicKeySave_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeySaveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeySaveImage m n := by
  apply ed25519publickeysaveDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeysaveDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem publicKeyExpand_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyExpandImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyExpandImage m n := by
  apply ed25519publickeyexpandDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyexpandDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem publicKeyMultiply_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyMultiplyImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyMultiplyImage m n := by
  apply ed25519publickeymultiplyDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeymultiplyDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem publicKeyEncode_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyEncodeImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyEncodeImage m n := by
  apply ed25519publickeyencodeDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyencodeDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem publicKeyReturn_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk publicKeyReturnImage m n := by
  apply ed25519publickeyreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyreturnDecodeStartsComplete]
  exact List.mem_range.mpr bound

structure PublicKeyPlacement (s : CPU) where
  save : SegmentAccess publicKeySaveImage publicKeySaveCode (s) (publicKeySaved s)
  expand : SegmentAccess publicKeyExpandImage publicKeyExpandCall (publicKeySaved s) (publicKeyExpandEntry s)
  multiply : SegmentAccess publicKeyMultiplyImage publicKeyMultiplyCall (publicKeyExpanded s) (publicKeyMultiplyEntry s)
  encode : SegmentAccess publicKeyEncodeImage publicKeyEncodeCall (publicKeyMultiplied s) (publicKeyEncodeEntry s)
  ret : SegmentAccess publicKeyReturnImage publicKeyReturnCode (publicKeyEncoded s) (publicKeyReturned s)
  expandPath : ExpandPlacement (publicKeyExpandEntry s)
  multiplyPath : PointMulPlacement (publicKeyMultiplyEntry s)
  encodePath : EncodePlacement (publicKeyEncodeEntry s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_sail (s : CPU) (seed : Vector UInt8 32)
    (expand : ExpandInvocation (publicKeyExpandEntry s) seed) (place : PublicKeyPlacement s) :
    NativePhase s (publicKeyReturned s) := by
  have saveCall := NativePhase.seed (SeedPhase.segment place.save (by decide +kernel) (by decide +kernel) publicKeySave_decode)
  have expandCall := NativePhase.seed (SeedPhase.segment place.expand (by decide +kernel) (by decide +kernel) publicKeyExpand_decode)
  have multiplyCall := NativePhase.seed (SeedPhase.segment place.multiply (by decide +kernel) (by decide +kernel) publicKeyMultiply_decode)
  have encodeCall := NativePhase.seed (SeedPhase.segment place.encode (by decide +kernel) (by decide +kernel) publicKeyEncode_decode)
  have retCall := NativePhase.seed (SeedPhase.segment place.ret (by decide +kernel) (by decide +kernel) publicKeyReturn_decode)
  have expanded : NativePhase (publicKeyExpandEntry s) (publicKeyExpanded s) := expandExecution_sail _ seed expand place.expandPath
  have multiplied : NativePhase (publicKeyMultiplyEntry s) (publicKeyMultiplied s) := pointMul_sail _ place.multiplyPath
  have encoded : NativePhase (publicKeyEncodeEntry s) (publicKeyEncoded s) := encode_sail _ place.encodePath
  exact saveCall.trans (expandCall.trans (expanded.trans (multiplyCall.trans (multiplied.trans
    (encodeCall.trans (encoded.trans retCall))))))

end Crypto.Ed25519.PublicKey.RISCV64
