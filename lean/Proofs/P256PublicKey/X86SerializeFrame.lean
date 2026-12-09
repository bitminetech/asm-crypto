import Proofs.P256PublicKey.X86SerializeOutside

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000

/-- Before its final status instruction, serialization only writes the output buffer. -/
theorem emitted_outside {base : Val} {a : Authority} {s t : Cpu} (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rsi)
    (p : Val) (outside : ¬(output s).Contains p) : (emittedY t).mem.read p = t.mem.read p := by
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := by rw [tagged, tag]; exact live
  have tagPtr : (tagged t).regs.get .rbp = s.regs.get .rsi := by rw [tagged, tag]; exact ptr
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xPtr : (loadedX t).regs.get .rbp = s.regs.get .rsi := xLoad.output.trans tagPtr
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have xStoreLive : (emittedX t).ms = none := xStore.live.trans xLive
  have xStorePtr : (emittedX t).regs.get .rbp = s.regs.get .rsi := xStore.output.trans xPtr
  have yLoad := coordinate_loaded (emittedX t) 256 xStoreLive
  have yLive : (loadedY t).ms = none := yLoad.live.trans xStoreLive
  have yPtr : (loadedY t).regs.get .rbp = s.regs.get .rsi := yLoad.output.trans xStorePtr
  have yStore := coordinate_emitted (loadedY t) 33 yLive
  have sliceValid (off : Nat) (fits : off + 32 ≤ 65) :
      (⟨s.regs.get .rsi + BitVec.ofNat 64 off, 32⟩ : Region).Valid :=
    regionSlice_valid (output s) off 32 c.outputWrite.valid fits
  have sliceAway (off : Nat) (fits : off + 32 ≤ 65) :
      ¬(⟨s.regs.get .rsi + BitVec.ofNat 64 off, 32⟩ : Region).Contains p :=
    fun hit => outside (regionSlice_inside (output s) off 32 c.outputWrite.valid fits p hit)
  have xKeep := coordinate_memory_outside (loadedX t) 1 p (by rw [xPtr]; exact sliceValid 1 (by decide))
    (by rw [xPtr]; exact sliceAway 1 (by decide))
  have yKeep := coordinate_memory_outside (loadedY t) 33 p (by rw [yPtr]; exact sliceValid 33 (by decide))
    (by rw [yPtr]; exact sliceAway 33 (by decide))
  have tagAway : p ≠ t.regs.get .rbp := by
    intro eq
    apply outside
    rw [eq, ptr]
    simpa [output] using Crypto.ARM64.Imported.caller_region_contains_offset (output s) c.outputWrite.valid 0 (by change 0 < 65; decide)
  have ym : (emittedY t).mem = coordinateMemory (loadedY t) 33 := yStore.memory
  have yl : (loadedY t).mem = (emittedX t).mem := yLoad.memory
  have xm : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
  have xl : (loadedX t).mem = (tagged t).mem := xLoad.memory
  rw [ym, yKeep, yl, xm, xKeep, xl, tagged, tag]
  exact Mem.read_write_ne _ _ _ _ tagAway

end Crypto.P256.PublicKey.X86_64
