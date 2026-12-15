import Proofs.Secp256k1ECDH.X86SerializeOutput

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

theorem serialized_tag {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rdx) :
    (serialized t).mem.read (s.regs.get .rdx) = tagValue t := by
  have xPtr := (serializer_pointers t live).trans ptr
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := tag.live
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have xMem : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
  have xLoadMem : (loadedX t).mem = (tagged t).mem := xLoad.memory
  have serialMem := (serialized_state t live).2.2.2.1
  have tagInside : (regionSlice (output s) 0 1).Contains (s.regs.get .rdx) := by
    have z := caller_region_contains_offset (regionSlice (output s) 0 1)
      (regionSlice_valid (output s) 0 1 c.outputWrite.valid (by change 1 ≤ 33; decide)) 0 (by change 0 < 1; decide)
    simpa [regionSlice, output] using z
  have xApart := regionSlices_disjoint (output s) 0 1 1 32 c.outputWrite.valid (by decide) (by change 33 ≤ 33; decide)
  have xValid : (⟨(loadedX t).regs.get .rbp + 1#64, 32⟩ : Region).Valid := by
    rw [xPtr]; exact regionSlice_valid (output s) 1 32 c.outputWrite.valid (by change 33 ≤ 33; decide)
  have xAway : ¬(⟨(loadedX t).regs.get .rbp + 1#64, 32⟩ : Region).Contains (s.regs.get .rdx) := by
    rw [xPtr]; exact fun hit => xApart _ ⟨tagInside, hit⟩
  have xKeep := coordinate_memory_outside (loadedX t) 1 _ xValid xAway
  rw [serialMem, xMem, xKeep, xLoadMem, tag.memory, ptr]
  exact Mem.read_write_same _ _ _

end Crypto.Secp256k1.ECDH.X86_64
