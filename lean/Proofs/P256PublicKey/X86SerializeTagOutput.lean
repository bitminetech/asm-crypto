import Proofs.P256PublicKey.X86SerializeOutput

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

theorem serialized_tag {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rsi) :
    (serialized t).mem.read (s.regs.get .rsi) = 4#8 := by
  obtain ⟨xPtr, yPtr, yLive⟩ := serializer_pointers t live
  rw [ptr] at xPtr yPtr
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := by rw [tagged, tag]; exact live
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have yLoad := coordinate_loaded (emittedX t) 256 (xStore.live.trans xLive)
  have yStore := coordinate_emitted (loadedY t) 33 yLive
  have xMem : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
  have yMem : (emittedY t).mem = coordinateMemory (loadedY t) 33 := yStore.memory
  have xLoadMem : (loadedX t).mem = (tagged t).mem := xLoad.memory
  have yLoadMem : (loadedY t).mem = (emittedX t).mem := yLoad.memory
  have serialMem := (serialized_state t live).2.2.2.1
  have tagInside : (regionSlice (output s) 0 1).Contains (s.regs.get .rsi) := by
    have z := caller_region_contains_offset (regionSlice (output s) 0 1)
      (regionSlice_valid (output s) 0 1 c.outputWrite.valid (by change 1 ≤ 65; decide)) 0 (by change 0 < 1; decide)
    simpa [regionSlice, output] using z
  have xApart := regionSlices_disjoint (output s) 0 1 1 32 c.outputWrite.valid (by decide) (by change 33 ≤ 65; decide)
  have yApart := regionSlices_disjoint (output s) 0 1 33 32 c.outputWrite.valid (by decide) (by change 65 ≤ 65; decide)
  have xValid : (⟨(loadedX t).regs.get .rbp + 1#64, 32⟩ : Region).Valid := by
    rw [xPtr]; exact regionSlice_valid (output s) 1 32 c.outputWrite.valid (by change 33 ≤ 65; decide)
  have yValid : (⟨(loadedY t).regs.get .rbp + 33#64, 32⟩ : Region).Valid := by
    rw [yPtr]; exact regionSlice_valid (output s) 33 32 c.outputWrite.valid (by change 65 ≤ 65; decide)
  have xAway : ¬(⟨(loadedX t).regs.get .rbp + 1#64, 32⟩ : Region).Contains (s.regs.get .rsi) := by
    rw [xPtr]; exact fun hit => xApart _ ⟨tagInside, hit⟩
  have yAway : ¬(⟨(loadedY t).regs.get .rbp + 33#64, 32⟩ : Region).Contains (s.regs.get .rsi) := by
    rw [yPtr]; exact fun hit => yApart _ ⟨tagInside, hit⟩
  have xKeep := coordinate_memory_outside (loadedX t) 1 _ xValid xAway
  have yKeep := coordinate_memory_outside (loadedY t) 33 _ yValid yAway
  rw [serialMem, yMem, yKeep, yLoadMem, xMem, xKeep, xLoadMem, tagged, tag, ptr]
  exact Mem.read_write_same _ _ _

end Crypto.P256.PublicKey.X86_64
