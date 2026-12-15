import Proofs.Secp256k1ECDH.X86SerializeState

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The machine serializer loads and emits each coordinate in order. -/
theorem serializer_phases (s : Cpu) (live : s.ms = none) :
    (tagged s).mem = s.mem.write (s.regs.get .rbp) (tagValue s) ∧
    limbs (loadedX s) = readLimbs (tagged s).mem ((tagged s).regs.get .rsp + 224#64) ∧
    (emittedX s).mem = coordinateMemory (loadedX s) 1 ∧
    (emittedX s).regs.get .rsp = s.regs.get .rsp ∧
    (emittedX s).regs.get .rbp = s.regs.get .rbp ∧
    (emittedX s).ms = none := by
  have tag := tag_effect s live
  have tagLive : (tagged s).ms = none := tag.live
  have tagStack : (tagged s).regs.get .rsp = s.regs.get .rsp := tag.stack
  have tagOutput : (tagged s).regs.get .rbp = s.regs.get .rbp := tag.pointer
  have xLoad := coordinate_loaded (tagged s) 224 tagLive
  have xLoadLive : (loadedX s).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX s) 1 xLoadLive
  have xStoreLive : (emittedX s).ms = none := xStore.live.trans xLoadLive
  exact ⟨tag.memory, xLoad.words, xStore.memory, xStore.stack.trans (xLoad.stack.trans tagStack),
    xStore.output.trans (xLoad.output.trans tagOutput), xStoreLive⟩

end Crypto.Secp256k1.ECDH.X86_64
