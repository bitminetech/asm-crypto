import Proofs.P256PublicKey.X86SerializePointers

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

/-- Both coordinates reach the output as big-endian bytes. -/
theorem serialized_coordinate_bytes {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rsi)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) (n : Fin 32) :
    (serialized t).mem.read (s.regs.get .rsi + 1#64 + BitVec.ofNat 64 n.val) =
      ((toBE 32 (Crypto.P256.ModMul.X86_64.readLimbs t.mem (t.regs.get .rsp + 224#64)).value).get n).toBitVec ∧
    (serialized t).mem.read (s.regs.get .rsi + 33#64 + BitVec.ofNat 64 n.val) =
      ((toBE 32 (Crypto.P256.ModMul.X86_64.readLimbs t.mem (t.regs.get .rsp + 256#64)).value).get n).toBitVec := by
  obtain ⟨xPtr, yPtr, yLive⟩ := serializer_pointers t live
  rw [ptr] at xPtr yPtr
  obtain ⟨xValue, yValue⟩ := serializer_input_values c live ptr stack
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := by rw [tagged, tag]; exact live
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have yLoad := coordinate_loaded (emittedX t) 256 (xStore.live.trans xLive)
  have yStore := coordinate_emitted (loadedY t) 33 yLive
  have xMem : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
  have yMem : (emittedY t).mem = coordinateMemory (loadedY t) 33 := yStore.memory
  have yLoadMem : (loadedY t).mem = (emittedX t).mem := yLoad.memory
  have serialMem := (serialized_state t live).2.2.2.1
  have xByte := coordinate_memory_byte (loadedX t) 1 n
  have yByte := coordinate_memory_byte (loadedY t) 33 n
  rw [xPtr, xValue] at xByte
  rw [yPtr, yValue] at yByte
  have xInside : (regionSlice (output s) 1 32).Contains (s.regs.get .rsi + 1#64 + BitVec.ofNat 64 n.val) := by
    exact caller_region_contains_offset _ (regionSlice_valid (output s) 1 32 c.outputWrite.valid (by change 33 ≤ 65; decide)) n.val n.isLt
  have yApart := regionSlices_disjoint (output s) 1 32 33 32 c.outputWrite.valid (by decide) (by change 65 ≤ 65; decide)
  have yValid : (⟨(loadedY t).regs.get .rbp + 33#64, 32⟩ : Region).Valid := by
    rw [yPtr]
    exact regionSlice_valid (output s) 33 32 c.outputWrite.valid (by change 65 ≤ 65; decide)
  have yOutside : ¬(⟨(loadedY t).regs.get .rbp + 33#64, 32⟩ : Region).Contains
      (s.regs.get .rsi + 1#64 + BitVec.ofNat 64 n.val) := by
    rw [yPtr]
    exact fun hit => yApart _ ⟨xInside, hit⟩
  have unchanged := coordinate_memory_outside (loadedY t) 33 _ yValid yOutside
  constructor
  · rw [serialMem, yMem, unchanged, yLoadMem, xMem]
    exact xByte
  · rw [serialMem, yMem]
    exact yByte

end Crypto.P256.PublicKey.X86_64
