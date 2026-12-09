import Proofs.P256PublicKey.X86SerializeState

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The machine serializer loads and emits each coordinate in order. -/
theorem serializer_phases (s : Cpu) (live : s.ms = none) :
    (tagged s).mem = s.mem.write (s.regs.get .rbp) 4#8 ∧
    limbs (loadedX s) = readLimbs (tagged s).mem ((tagged s).regs.get .rsp + 224#64) ∧
    (emittedX s).mem = coordinateMemory (loadedX s) 1 ∧
    limbs (loadedY s) = readLimbs (emittedX s).mem ((emittedX s).regs.get .rsp + 256#64) ∧
    (emittedY s).mem = coordinateMemory (loadedY s) 33 ∧
    (emittedY s).regs.get .rsp = s.regs.get .rsp ∧
    (emittedY s).regs.get .rbp = s.regs.get .rbp ∧
    (emittedY s).ms = none := by
  have tag := tag_effect s live
  have tagLive : (tagged s).ms = none := by rw [tagged, tag]; exact live
  have tagStack : (tagged s).regs.get .rsp = s.regs.get .rsp := by rw [tagged, tag]
  have tagOutput : (tagged s).regs.get .rbp = s.regs.get .rbp := by rw [tagged, tag]
  have xLoad := coordinate_loaded (tagged s) 224 tagLive
  have xLoadLive : (loadedX s).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX s) 1 xLoadLive
  have xStoreLive : (emittedX s).ms = none := xStore.live.trans xLoadLive
  have yLoad := coordinate_loaded (emittedX s) 256 xStoreLive
  have yLoadLive : (loadedY s).ms = none := yLoad.live.trans xStoreLive
  have yStore := coordinate_emitted (loadedY s) 33 yLoadLive
  exact ⟨by rw [tagged, tag], xLoad.words, xStore.memory, yLoad.words, yStore.memory,
    yStore.stack.trans (yLoad.stack.trans (xStore.stack.trans (xLoad.stack.trans tagStack))),
    yStore.output.trans (yLoad.output.trans (xStore.output.trans (xLoad.output.trans tagOutput))),
    yStore.live.trans yLoadLive⟩

end Crypto.P256.PublicKey.X86_64
