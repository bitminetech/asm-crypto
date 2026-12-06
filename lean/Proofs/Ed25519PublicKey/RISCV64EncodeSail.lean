import Proofs.Ed25519PublicKey.RISCV64PowerSail
import Proofs.Ed25519PublicKey.RISCV64FreezeCall
import Proofs.Ed25519PublicKey.SailEd25519EncodeEntryDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodePowerDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodeXDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodeYDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodeFreezeXDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodeFreezeYDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodeFinishDecode
import Proofs.Ed25519PublicKey.SailEd25519EncodeReturnDecode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)

def encodeSaved (s : CPU) := execute encodeEntryCode s
def encodePowerEntry (s : CPU) := execute encodePowerCall (encodeSaved s)
def encodeReciprocal (s : CPU) := powerReturned (encodePowerEntry s)
def encodeXEntry (s : CPU) := execute encodeXCall (encodeReciprocal s)
def encodeRawX (s : CPU) := execute FieldOperation.mul.program (encodeXEntry s)
def encodeYEntry (s : CPU) := execute encodeYCall (encodeRawX s)
def encodeRawY (s : CPU) := execute FieldOperation.mul.program (encodeYEntry s)
def encodeFreezeXEntry (s : CPU) := execute encodeFreezeXCall (encodeRawY s)
def encodeCanonicalX (s : CPU) := freezeReturned (encodeFreezeXEntry s)
def encodeFreezeYEntry (s : CPU) := execute encodeFreezeYCall (encodeCanonicalX s)
def encodeCanonicalY (s : CPU) := freezeReturned (encodeFreezeYEntry s)
def encodeStored (s : CPU) := execute encodeFinishCode (encodeCanonicalY s)
def encodeReturned (s : CPU) := execute encodeReturnCode (encodeStored s)

theorem encodeEntry_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeEntryImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeEntryImage m n := by
  apply ed25519encodeentryDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodeentryDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodePower_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodePowerImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodePowerImage m n := by
  apply ed25519encodepowerDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodepowerDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodeX_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeXImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeXImage m n := by
  apply ed25519encodexDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodexDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodeY_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeYImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeYImage m n := by
  apply ed25519encodeyDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodeyDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodeFreezeX_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeFreezeXImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeFreezeXImage m n := by
  apply ed25519encodefreezexDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodefreezexDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodeFreezeY_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeFreezeYImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeFreezeYImage m n := by
  apply ed25519encodefreezeyDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodefreezeyDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodeFinish_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeFinishImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeFinishImage m n := by
  apply ed25519encodefinishDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodefinishDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem encodeRet_decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeReturnImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeReturnImage m n := by
  apply ed25519encodereturnDecodeAtStarts m profile
  rw [← Option.some.inj ed25519encodereturnDecodeStartsComplete]
  exact List.mem_range.mpr bound

structure EncodePlacement (s : CPU) where
  entry : SegmentAccess encodeEntryImage encodeEntryCode (s) (encodeSaved s)
  power : SegmentAccess encodePowerImage encodePowerCall (encodeSaved s) (encodePowerEntry s)
  x : SegmentAccess encodeXImage encodeXCall (encodeReciprocal s) (encodeXEntry s)
  y : SegmentAccess encodeYImage encodeYCall (encodeRawX s) (encodeYEntry s)
  freezeX : SegmentAccess encodeFreezeXImage encodeFreezeXCall (encodeRawY s) (encodeFreezeXEntry s)
  freezeY : SegmentAccess encodeFreezeYImage encodeFreezeYCall (encodeCanonicalX s) (encodeFreezeYEntry s)
  finish : SegmentAccess encodeFinishImage encodeFinishCode (encodeCanonicalY s) (encodeStored s)
  ret : SegmentAccess encodeReturnImage encodeReturnCode (encodeStored s) (encodeReturned s)
  powerPath : PowerPlacement (encodePowerEntry s)
  mulX : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program (encodeXEntry s) (encodeRawX s)
  mulY : SegmentAccess FieldOperation.mul.image FieldOperation.mul.program (encodeYEntry s) (encodeRawY s)
  frozenX : SegmentAccess freezeImage Crypto.Ed25519.Freeze.RISCV64.program (encodeFreezeXEntry s) (encodeCanonicalX s)
  frozenY : SegmentAccess freezeImage Crypto.Ed25519.Freeze.RISCV64.program (encodeFreezeYEntry s) (encodeCanonicalY s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem encode_sail (s : CPU) (place : EncodePlacement s) : NativePhase s (encodeReturned s) := by
  have entry := NativePhase.seed (SeedPhase.segment place.entry (by decide +kernel) (by decide +kernel) encodeEntry_decode)
  have power := NativePhase.seed (SeedPhase.segment place.power (by decide +kernel) (by decide +kernel) encodePower_decode)
  have x := NativePhase.seed (SeedPhase.segment place.x (by decide +kernel) (by decide +kernel) encodeX_decode)
  have y := NativePhase.seed (SeedPhase.segment place.y (by decide +kernel) (by decide +kernel) encodeY_decode)
  have freezeX := NativePhase.seed (SeedPhase.segment place.freezeX (by decide +kernel) (by decide +kernel) encodeFreezeX_decode)
  have freezeY := NativePhase.seed (SeedPhase.segment place.freezeY (by decide +kernel) (by decide +kernel) encodeFreezeY_decode)
  have finish := NativePhase.seed (SeedPhase.segment place.finish (by decide +kernel) (by decide +kernel) encodeFinish_decode)
  have ret := NativePhase.seed (SeedPhase.segment place.ret (by decide +kernel) (by decide +kernel) encodeRet_decode)
  have powered : NativePhase (encodePowerEntry s) (encodeReciprocal s) := power_sail _ place.powerPath
  have mulX := field_sail .mul _ place.mulX
  have mulY := field_sail .mul _ place.mulY
  have canonX := freezeCall_sail _ place.frozenX
  have canonY := freezeCall_sail _ place.frozenY
  exact entry.trans (power.trans (powered.trans (x.trans (mulX.trans (y.trans (mulY.trans
    (freezeX.trans (canonX.trans (freezeY.trans (canonY.trans (finish.trans ret)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem encode_borrowed (s : CPU) (place : EncodePlacement s) {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (encodeReturned s) := by
  have save : BorrowedPhase scope.protected s (encodeSaved s) :=
    borrowedSegmentFromPermissions place.entry (by decide +kernel) (by decide +kernel) encodeEntry_decode rights
  have powerCall : BorrowedPhase scope.protected (encodeSaved s) (encodePowerEntry s) :=
    borrowedSegmentFromPermissions place.power (by decide +kernel) (by decide +kernel) encodePower_decode (rights.preserved save.permissions)
  have afterPowerCall := save.trans powerCall
  have power : BorrowedPhase scope.protected (encodePowerEntry s) (encodeReciprocal s) :=
    power_borrowed _ place.powerPath (rights.preserved afterPowerCall.permissions)
  have afterPower := afterPowerCall.trans power
  have xCall : BorrowedPhase scope.protected (encodeReciprocal s) (encodeXEntry s) :=
    borrowedSegmentFromPermissions place.x (by decide +kernel) (by decide +kernel) encodeX_decode (rights.preserved afterPower.permissions)
  have afterXCall := afterPower.trans xCall
  have x : BorrowedPhase scope.protected (encodeXEntry s) (encodeRawX s) :=
    field_borrowed .mul _ place.mulX (rights.preserved afterXCall.permissions)
  have afterX := afterXCall.trans x
  have yCall : BorrowedPhase scope.protected (encodeRawX s) (encodeYEntry s) :=
    borrowedSegmentFromPermissions place.y (by decide +kernel) (by decide +kernel) encodeY_decode (rights.preserved afterX.permissions)
  have afterYCall := afterX.trans yCall
  have y : BorrowedPhase scope.protected (encodeYEntry s) (encodeRawY s) :=
    field_borrowed .mul _ place.mulY (rights.preserved afterYCall.permissions)
  have afterY := afterYCall.trans y
  have freezeXCall : BorrowedPhase scope.protected (encodeRawY s) (encodeFreezeXEntry s) :=
    borrowedSegmentFromPermissions place.freezeX (by decide +kernel) (by decide +kernel) encodeFreezeX_decode (rights.preserved afterY.permissions)
  have afterFreezeXCall := afterY.trans freezeXCall
  have freezeX : BorrowedPhase scope.protected (encodeFreezeXEntry s) (encodeCanonicalX s) :=
    freezeCall_borrowed _ place.frozenX (rights.preserved afterFreezeXCall.permissions)
  have afterFreezeX := afterFreezeXCall.trans freezeX
  have freezeYCall : BorrowedPhase scope.protected (encodeCanonicalX s) (encodeFreezeYEntry s) :=
    borrowedSegmentFromPermissions place.freezeY (by decide +kernel) (by decide +kernel) encodeFreezeY_decode (rights.preserved afterFreezeX.permissions)
  have afterFreezeYCall := afterFreezeX.trans freezeYCall
  have freezeY : BorrowedPhase scope.protected (encodeFreezeYEntry s) (encodeCanonicalY s) :=
    freezeCall_borrowed _ place.frozenY (rights.preserved afterFreezeYCall.permissions)
  have afterFreezeY := afterFreezeYCall.trans freezeY
  have store : BorrowedPhase scope.protected (encodeCanonicalY s) (encodeStored s) :=
    borrowedSegmentFromPermissions place.finish (by decide +kernel) (by decide +kernel) encodeFinish_decode (rights.preserved afterFreezeY.permissions)
  have afterStore := afterFreezeY.trans store
  have ret : BorrowedPhase scope.protected (encodeStored s) (encodeReturned s) :=
    borrowedSegmentFromPermissions place.ret (by decide +kernel) (by decide +kernel) encodeRet_decode (rights.preserved afterStore.permissions)
  exact afterStore.trans ret

end Crypto.Ed25519.PublicKey.RISCV64
