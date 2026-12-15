import Proofs.Secp256k1ECDH.X86SerializeOutside

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000

/-- Before its final status instruction, serialization only writes the output buffer. -/
theorem emitted_outside {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rdx)
    (p : Val) (outside : ¬(output s).Contains p) : (emittedX t).mem.read p = t.mem.read p := by
  have tag := tag_effect t live
  have tagLive : (tagged t).ms = none := tag.live
  have tagPtr : (tagged t).regs.get .rbp = s.regs.get .rdx := tag.pointer.trans ptr
  have xLoad := coordinate_loaded (tagged t) 224 tagLive
  have xLive : (loadedX t).ms = none := xLoad.live.trans tagLive
  have xPtr : (loadedX t).regs.get .rbp = s.regs.get .rdx := xLoad.output.trans tagPtr
  have xStore := coordinate_emitted (loadedX t) 1 xLive
  have sliceValid (off : Nat) (fits : off + 32 ≤ 33) :
      (⟨s.regs.get .rdx + BitVec.ofNat 64 off, 32⟩ : Region).Valid :=
    regionSlice_valid (output s) off 32 c.outputWrite.valid fits
  have sliceAway (off : Nat) (fits : off + 32 ≤ 33) :
      ¬(⟨s.regs.get .rdx + BitVec.ofNat 64 off, 32⟩ : Region).Contains p :=
    fun hit => outside (regionSlice_inside (output s) off 32 c.outputWrite.valid fits p hit)
  have xKeep := coordinate_memory_outside (loadedX t) 1 p (by rw [xPtr]; exact sliceValid 1 (by decide))
    (by rw [xPtr]; exact sliceAway 1 (by decide))
  have tagAway : p ≠ t.regs.get .rbp := by
    intro eq
    apply outside
    rw [eq, ptr]
    simpa [output] using Crypto.ARM64.Imported.caller_region_contains_offset (output s) c.outputWrite.valid 0 (by change 0 < 33; decide)
  have xm : (emittedX t).mem = coordinateMemory (loadedX t) 1 := xStore.memory
  have xl : (loadedX t).mem = (tagged t).mem := xLoad.memory
  rw [xm, xKeep, xl, tag.memory]
  exact Mem.read_write_ne _ _ _ _ tagAway

end Crypto.Secp256k1.ECDH.X86_64
