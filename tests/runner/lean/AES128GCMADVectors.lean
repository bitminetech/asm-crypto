import Reference.AES128GCMAD

open Crypto.Reference
open EthLib.Base.ByteOrder (toBE)

private def zeroKey : AES128Key := toBE 16 0
private def zeroIv : GcmIv := toBE 12 0
private def empty : ByteList := ⟨24, 24, ⟨#[]⟩⟩
private def wire (size value : Nat) : ByteList := ⟨24 + size, 24, ⟨(toBE size value).toArray⟩⟩

private def observe (result : Nat × Option ByteList) : Nat × Option (Nat × Nat × Array UInt8) :=
  (result.1, result.2.map fun msg => (msg.size, msg.offset, msg.bytes.data))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
example : observe (gcmAD zeroKey zeroIv (wire 16 0x58e2fccefa7e3061367f1d57a4e7455a) empty 24) =
    (0, some (24, 24, #[])) :=
  by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5500000 in
example : observe (gcmAD zeroKey zeroIv
    (wire 32 0x0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf) empty 40) =
    (0, some (40, 24, (toBE 16 0).toArray)) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
example : observe (gcmAD zeroKey zeroIv (wire 16 0x58e2fccefa7e3061367f1d57a4e7455b) empty 24) = (3, none) :=
  by decide +kernel

example : observe (gcmAD zeroKey zeroIv (wire 15 0) empty 0) = (3, none) := by decide +kernel
example : observe (gcmAD zeroKey zeroIv (wire 16 0) empty 23) = (1, none) := by decide +kernel
