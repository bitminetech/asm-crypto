import Proofs.Ed25519PublicKey.RISCV64BorrowedSHA
import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments
import Proofs.Ed25519PublicKey.RISCV64PublicKeyCursors
import Proofs.Ed25519PublicKey.LinkedScope

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def publicKeyScope (s : CPU) : BorrowScope :=
  callScope .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)

private theorem saveCertificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeySaveImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk publicKeySaveImage m n := by
  apply ed25519publickeysaveDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeysaveDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem expandCertificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyExpandImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk publicKeyExpandImage m n := by
  apply ed25519publickeyexpandDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyexpandDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem multiplyCertificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyMultiplyImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk publicKeyMultiplyImage m n := by
  apply ed25519publickeymultiplyDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeymultiplyDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem encodeCertificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyEncodeImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk publicKeyEncodeImage m n := by
  apply ed25519publickeyencodeDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyencodeDecodeStartsComplete]
  exact List.mem_range.mpr bound

private theorem returnCertificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < publicKeyReturnImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk publicKeyReturnImage m n := by
  apply ed25519publickeyreturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519publickeyreturnDecodeStartsComplete]
  exact List.mem_range.mpr bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem borrowed_save {s : CPU} {scope : BorrowScope}
    (path : PublicKeyPlacement s) (rights : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (publicKeySaved s) :=
  borrowedSegmentFromPermissions (bytes := publicKeySaveImage) (code := publicKeySaveCode)
    (s := s) path.save (by decide +kernel) (by decide +kernel) saveCertificate rights

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem borrowed_expand {s : CPU} {scope : BorrowScope}
    (path : PublicKeyPlacement s) (rights : ScopedPermissions scope (publicKeySaved s).mem) :
    BorrowedPhase scope.protected (publicKeySaved s) (publicKeyExpandEntry s) :=
  borrowedSegmentFromPermissions (bytes := publicKeyExpandImage) (code := publicKeyExpandCall)
    (s := (publicKeySaved s)) path.expand (by decide +kernel) (by decide +kernel) expandCertificate rights

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem borrowed_multiply {s : CPU} {scope : BorrowScope}
    (path : PublicKeyPlacement s) (rights : ScopedPermissions scope (publicKeyExpanded s).mem) :
    BorrowedPhase scope.protected (publicKeyExpanded s) (publicKeyMultiplyEntry s) :=
  borrowedSegmentFromPermissions (bytes := publicKeyMultiplyImage) (code := publicKeyMultiplyCall)
    (s := (publicKeyExpanded s)) path.multiply (by decide +kernel) (by decide +kernel) multiplyCertificate rights

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem borrowed_encode {s : CPU} {scope : BorrowScope}
    (path : PublicKeyPlacement s) (rights : ScopedPermissions scope (publicKeyMultiplied s).mem) :
    BorrowedPhase scope.protected (publicKeyMultiplied s) (publicKeyEncodeEntry s) :=
  borrowedSegmentFromPermissions (bytes := publicKeyEncodeImage) (code := publicKeyEncodeCall)
    (s := (publicKeyMultiplied s)) path.encode (by decide +kernel) (by decide +kernel) encodeCertificate rights

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem borrowed_ret {s : CPU} {scope : BorrowScope}
    (path : PublicKeyPlacement s) (rights : ScopedPermissions scope (publicKeyEncoded s).mem) :
    BorrowedPhase scope.protected (publicKeyEncoded s) (publicKeyReturned s) :=
  borrowedSegmentFromPermissions (bytes := publicKeyReturnImage) (code := publicKeyReturnCode)
    (s := (publicKeyEncoded s)) path.ret (by decide +kernel) (by decide +kernel) returnCertificate rights

set_option maxRecDepth 8192 in
private theorem borrowed_expandBody {s : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (place : PublicKeyPlacement s) (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (rights : ScopedPermissions scope (publicKeyExpandEntry s).mem) :
    BorrowedPhase scope.protected (publicKeyExpandEntry s) (publicKeyExpanded s) :=
  expandExecution_borrowed _ place.expandPath rights (fun grant =>
    BorrowedPhase.fromSeed (Crypto.SHA512Block.RISCV64.seedWrapper_borrowed _ seed expand.callInputs place.expandPath.sha) grant)

private theorem borrowed_multiplyBody {s : CPU} {scope : BorrowScope}
    (place : PublicKeyPlacement s) (rights : ScopedPermissions scope (publicKeyMultiplyEntry s).mem) :
    BorrowedPhase scope.protected (publicKeyMultiplyEntry s) (publicKeyMultiplied s) :=
  pointMul_borrowed _ place.multiplyPath rights

private theorem borrowed_encodeBody {s : CPU} {scope : BorrowScope}
    (place : PublicKeyPlacement s) (rights : ScopedPermissions scope (publicKeyEncodeEntry s).mem) :
    BorrowedPhase scope.protected (publicKeyEncodeEntry s) (publicKeyEncoded s) :=
  encode_borrowed _ place.encodePath rights

attribute [local irreducible] publicKeySaved publicKeyExpanded publicKeyMultiplied publicKeyEncoded publicKeyReturned
  publicKeyExpandEntry publicKeyMultiplyEntry publicKeyEncodeEntry

set_option maxRecDepth 8192 in
theorem publicKey_assembleBorrowed {s : CPU}
    (path : PublicKeyPlacement s) (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (expanded : BorrowedPhase (publicKeyScope s).protected (publicKeyExpandEntry s) (publicKeyExpanded s))
    (multiplied : BorrowedPhase (publicKeyScope s).protected (publicKeyMultiplyEntry s) (publicKeyMultiplied s))
    (encoded : BorrowedPhase (publicKeyScope s).protected (publicKeyEncodeEntry s) (publicKeyEncoded s)) :
    BorrowedPhase (publicKeyScope s).protected s (publicKeyReturned s) := by
  have saved := borrowed_save path rights
  have startExpand := borrowed_expand path (rights.preserved saved.permissions)
  have prefixExpand := (saved.trans startExpand).trans expanded
  have startMultiply := borrowed_multiply path (rights.preserved prefixExpand.permissions)
  have prefixMultiply := (prefixExpand.trans startMultiply).trans multiplied
  have startEncode := borrowed_encode path (rights.preserved prefixMultiply.permissions)
  have prefixEncode := (prefixMultiply.trans startEncode).trans encoded
  exact prefixEncode.trans (borrowed_ret path (rights.preserved prefixEncode.permissions))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_borrowedToMultiply {s : CPU} {seed : Vector UInt8 32}
    (place : PublicKeyPlacement s) (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (rights : ScopedPermissions (publicKeyScope s) s.mem) :
    BorrowedPhase (publicKeyScope s).protected s (publicKeyMultiplyEntry s) := by
  have saved := borrowed_save place rights
  have expandReady := borrowed_expand place (rights.preserved saved.permissions)
  have calledExpand := saved.trans expandReady
  have expanded := borrowed_expandBody place expand (rights.preserved calledExpand.permissions)
  have afterExpand := calledExpand.trans expanded
  have multiplyReady := borrowed_multiply place (rights.preserved afterExpand.permissions)
  exact afterExpand.trans multiplyReady

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_borrowed {s : CPU} {seed : Vector UInt8 32}
    (place : PublicKeyPlacement s) (expand : ExpandInvocation (publicKeyExpandEntry s) seed)
    (rights : ScopedPermissions (publicKeyScope s) s.mem) :
    BorrowedPhase (publicKeyScope s).protected s (publicKeyReturned s) := by
  have calledMultiply := publicKey_borrowedToMultiply place expand rights
  have multiplied := borrowed_multiplyBody place (rights.preserved calledMultiply.permissions)
  have afterMultiply := calledMultiply.trans multiplied
  have encodeReady := borrowed_encode place (rights.preserved afterMultiply.permissions)
  have calledEncode := afterMultiply.trans encodeReady
  have encoded := borrowed_encodeBody place (rights.preserved calledEncode.permissions)
  have afterEncode := calledEncode.trans encoded
  exact afterEncode.trans (borrowed_ret place (rights.preserved afterEncode.permissions))

end Crypto.Ed25519.PublicKey.RISCV64
