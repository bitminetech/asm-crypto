import Proofs.P256PublicKey.X86SuccessReturn

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.P256.PointAffine.X86_64 (read_limbs_agree)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

/-- The serializer loads the original affine coordinates; output writes cannot alias the frame. -/
theorem serializer_input_values {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rsi)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    (limbs (loadedX t)).value = (readLimbs t.mem (t.regs.get .rsp + 224#64)).value ∧
    (limbs (loadedY t)).value = (readLimbs t.mem (t.regs.get .rsp + 256#64)).value := by
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := by rw [tagged, tag]; exact live
  have tagStack : (tagged t).regs.get .rsp = t.regs.get .rsp := by rw [tagged, tag]
  have tagPtr : (tagged t).regs.get .rbp = s.regs.get .rsi := by rw [tagged, tag]; exact ptr
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xPtr : (loadedX t).regs.get .rbp = s.regs.get .rsi := xLoad.output.trans tagPtr
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have xStoreLive : (emittedX t).ms = none := xStore.live.trans xLive
  have xStack : (emittedX t).regs.get .rsp = t.regs.get .rsp := xStore.stack.trans (xLoad.stack.trans tagStack)
  have yLoad := coordinate_loaded (emittedX t) 256 xStoreLive
  have tagAway (p : Val) (f : (frame s).Contains p) : p ≠ t.regs.get .rbp := by
    intro eq
    have atOutput : (output s).Contains p := by
      rw [eq, ptr]
      simpa [output] using Crypto.ARM64.Imported.caller_region_contains_offset (output s) c.outputWrite.valid 0 (by change 0 < 65; decide)
    exact c.frameOutput p ⟨f, atOutput⟩
  have sameTag (p : Val) (f : (frame s).Contains p) : (tagged t).mem.read p = t.mem.read p := by
    rw [tagged, tag]
    exact Mem.read_write_ne _ _ _ _ (tagAway p f)
  have xSlice : (⟨(loadedX t).regs.get .rbp + 1#64, 32⟩ : Region).Valid := by
    rw [xPtr]
    exact regionSlice_valid (output s) 1 32 c.outputWrite.valid (by change 33 ≤ 65; decide)
  have sameX (p : Val) (f : (frame s).Contains p) : (emittedX t).mem.read p = (tagged t).mem.read p := by
    have apart : ¬(⟨(loadedX t).regs.get .rbp + 1#64, 32⟩ : Region).Contains p := by
      rw [xPtr]
      exact fun hit => c.frameOutput p ⟨f, regionSlice_inside (output s) 1 32 c.outputWrite.valid (by change 33 ≤ 65; decide) p hit⟩
    have keep := coordinate_memory_outside (loadedX t) 1 p xSlice apart
    have mem : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
    rw [mem, keep]
    exact congrArg (fun m => m.read p) xLoad.memory
  have xWords := read_limbs_agree c.stackRead.valid sameTag 1144 (by change 1176 ≤ 1264; decide)
  have yWords := read_limbs_agree c.stackRead.valid (fun p h => (sameX p h).trans (sameTag p h)) 1176 (by change 1208 ≤ 1264; decide)
  have xAddr : (frame s).base + BitVec.ofNat 64 1144 = t.regs.get .rsp + 224#64 := by
    rw [stack]; change s.regs.get .rsp - 1264#64 + 1144#64 = _; bv_omega
  have yAddr : (frame s).base + BitVec.ofNat 64 1176 = t.regs.get .rsp + 256#64 := by
    rw [stack]; change s.regs.get .rsp - 1264#64 + 1176#64 = _; bv_omega
  rw [xAddr] at xWords
  rw [yAddr] at yWords
  have x : limbs (loadedX t) = readLimbs (tagged t).mem ((tagged t).regs.get .rsp + 224#64) := xLoad.words
  have y : limbs (loadedY t) = readLimbs (emittedX t).mem ((emittedX t).regs.get .rsp + 256#64) := yLoad.words
  rw [tagStack, xWords] at x
  rw [xStack, yWords] at y
  exact ⟨congrArg _ x, congrArg _ y⟩

end Crypto.P256.PublicKey.X86_64
