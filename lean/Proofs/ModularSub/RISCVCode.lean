import Models.ModularSubImage
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.P256.ModSub.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (scalar execute readLimbs accumulated finishCode writeLimbs finish_effect)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

def difference : List Op :=
  [scalar (.load .double 5#5 11#5 0#64) 4,
   scalar (.load .double 29#5 12#5 0#64) 4,
   .core (.sltu 30#5 5#5 29#5),
   .core (.core (.core (.sub 5#5 5#5 29#5))),
   scalar (.load .double 6#5 11#5 8#64) 4,
   scalar (.load .double 29#5 12#5 8#64) 4,
   .core (.sltu 31#5 6#5 29#5),
   .core (.core (.core (.sub 6#5 6#5 29#5))),
   .core (.sltu 14#5 6#5 30#5),
   .core (.core (.core (.sub 6#5 6#5 30#5))),
   scalar (.or 30#5 31#5 14#5) 4,
   scalar (.load .double 7#5 11#5 16#64) 4,
   scalar (.load .double 29#5 12#5 16#64) 4,
   .core (.sltu 31#5 7#5 29#5),
   .core (.core (.core (.sub 7#5 7#5 29#5))),
   .core (.sltu 14#5 7#5 30#5),
   .core (.core (.core (.sub 7#5 7#5 30#5))),
   scalar (.or 30#5 31#5 14#5) 4,
   scalar (.load .double 28#5 11#5 24#64) 4,
   scalar (.load .double 29#5 12#5 24#64) 4,
   .core (.sltu 31#5 28#5 29#5),
   .core (.core (.core (.sub 28#5 28#5 29#5))),
   .core (.sltu 14#5 28#5 30#5),
   .core (.core (.core (.sub 28#5 28#5 30#5))),
   scalar (.or 30#5 31#5 14#5) 4]

def correction : List Op :=
  [.core (.core (.core (.sub 30#5 0#5 30#5))),
   scalar (.load .double 29#5 13#5 0#64) 4,
   scalar (.and 29#5 29#5 30#5) 4,
   scalar (.add 5#5 5#5 29#5) 2,
   .core (.sltu 31#5 5#5 29#5),
   scalar (.load .double 29#5 13#5 8#64) 4,
   scalar (.and 29#5 29#5 30#5) 4,
   scalar (.add 6#5 6#5 29#5) 2,
   .core (.sltu 14#5 6#5 29#5),
   scalar (.add 6#5 6#5 31#5) 2,
   .core (.sltu 15#5 6#5 31#5),
   scalar (.or 31#5 14#5 15#5) 4,
   scalar (.load .double 29#5 13#5 16#64) 4,
   scalar (.and 29#5 29#5 30#5) 4,
   scalar (.add 7#5 7#5 29#5) 2,
   .core (.sltu 14#5 7#5 29#5),
   scalar (.add 7#5 7#5 31#5) 2,
   .core (.sltu 15#5 7#5 31#5),
   scalar (.or 31#5 14#5 15#5) 4,
   scalar (.load .double 29#5 13#5 24#64) 4,
   scalar (.and 29#5 29#5 30#5) 4,
   scalar (.add 28#5 28#5 29#5) 2,
   scalar (.add 28#5 28#5 31#5) 2]

def code : List Op := difference ++ correction ++ finishCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem code_exact : instructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.P256.ModSub.RISCV64
