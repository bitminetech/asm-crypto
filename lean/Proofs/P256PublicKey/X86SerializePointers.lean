import Proofs.P256PublicKey.X86SerializeInputs

namespace Crypto.P256.PublicKey.X86_64

open X86

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

theorem serializer_pointers (s : Cpu) (live : s.ms = none) :
    (loadedX s).regs.get .rbp = s.regs.get .rbp ∧
    (loadedY s).regs.get .rbp = s.regs.get .rbp ∧
    (loadedY s).ms = none := by
  have tag := tag_effect s live
  have tagLive : (tagged s).ms = none := by rw [tagged, tag]; exact live
  have tagPtr : (tagged s).regs.get .rbp = s.regs.get .rbp := by rw [tagged, tag]
  have x := coordinate_loaded (tagged s) 224 tagLive
  have xLive : (loadedX s).ms = none := x.live.trans tagLive
  have xPtr : (loadedX s).regs.get .rbp = s.regs.get .rbp := x.output.trans tagPtr
  have e := coordinate_emitted (loadedX s) 1 xLive
  have eLive : (emittedX s).ms = none := e.live.trans xLive
  have y := coordinate_loaded (emittedX s) 256 eLive
  exact ⟨xPtr, y.output.trans (e.output.trans xPtr), y.live.trans eLive⟩

end Crypto.P256.PublicKey.X86_64
