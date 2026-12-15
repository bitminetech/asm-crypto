import Proofs.P256ECDH.X86SerializeState

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000

/-- Before its final status instruction, serialization only writes the output buffer. -/
theorem emitted_outside {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (live : t.ms = none) (ptr : t.regs.get .rbp = s.regs.get .rdx)
    (p : Val) (outside : ¬(output s).Contains p) : (emittedX t).mem.read p = t.mem.read p := by
  have xLoad := coordinate_loaded t 224 live
  have xLive : (loadedX t).ms = none := xLoad.live.trans live
  have xPtr : (loadedX t).regs.get .rbp = s.regs.get .rdx := xLoad.output.trans ptr
  have xStore : CoordinateEmitted 0 (loadedX t) (emittedX t) := coordinate_emitted _ _ xLive
  have area : (⟨(loadedX t).regs.get .rbp + BitVec.ofNat 64 0,32⟩ : Region) = output s := by
    rw [xPtr, show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rfl
  rw [xStore.memory]
  have keep := coordinate_memory_outside (loadedX t) 0 p
    (area.symm ▸ c.outputWrite.valid) (area.symm ▸ outside)
  exact keep.trans (congrArg (fun m => m.read p) xLoad.memory)

end Crypto.P256.ECDH.X86_64
