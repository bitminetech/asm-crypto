import Proofs.Secp256k1ECDH.X86SerializeInputs

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

theorem serializer_pointers (s : Cpu) (live : s.ms = none) :
    (loadedX s).regs.get .rbp = s.regs.get .rbp := by
  have tag := tag_effect s live
  have tagLive : (tagged s).ms = none := tag.live
  have tagPtr : (tagged s).regs.get .rbp = s.regs.get .rbp := tag.pointer
  have x := coordinate_loaded (tagged s) 224 tagLive
  have xLive : (loadedX s).ms = none := x.live.trans tagLive
  have xPtr : (loadedX s).regs.get .rbp = s.regs.get .rbp := x.output.trans tagPtr
  exact xPtr

end Crypto.Secp256k1.ECDH.X86_64
