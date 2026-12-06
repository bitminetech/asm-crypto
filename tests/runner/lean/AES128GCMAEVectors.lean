import Reference.AES128GCMAE

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE)

private def zeroKey : AES128Key := toBE 16 0
private def zeroIv : GcmIv := toBE 12 0
private def empty : ByteArray := ⟨#[]⟩
private def zeroBlock : ByteArray := ⟨(toBE 16 0).toArray⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
example : ofBE (gcmSeal zeroKey zeroIv empty empty).data.toList =
    0x58e2fccefa7e3061367f1d57a4e7455a := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
example : ofBE (gcmSeal zeroKey zeroIv zeroBlock empty).data.toList =
    0x0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf := by decide +kernel
