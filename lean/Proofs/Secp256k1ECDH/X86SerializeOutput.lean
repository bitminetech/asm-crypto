import Proofs.Secp256k1ECDH.X86SerializePointers

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

/-- The x-coordinate reaches the output as big-endian bytes. -/
theorem serialized_coordinate_bytes {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rdx)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) (n : Fin 32) :
    (serialized t).mem.read (s.regs.get .rdx + 1#64 + BitVec.ofNat 64 n.val) =
      ((toBE 32 (Crypto.P256.ModMul.X86_64.readLimbs t.mem (t.regs.get .rsp + 224#64)).value).get n).toBitVec := by
  have xPtr := (serializer_pointers t live).trans ptr
  have xValue := serializer_input_values c live ptr stack
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := tag.live
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have xMem : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
  have serialMem := (serialized_state t live).2.2.2.1
  have xByte := coordinate_memory_byte (loadedX t) 1 n
  rw [xPtr, xValue] at xByte
  rw [serialMem, xMem]
  exact xByte

end Crypto.Secp256k1.ECDH.X86_64
