import Models.Ed25519ScalarAddImage
import Proofs.AES128CTR.RISCV64Code
import Proofs.Poly1305.RISCV64Emit

namespace Crypto.Ed25519.ScalarAdd.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)

def scalar (i : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar i width)

def addCode : List Op :=
  [scalar (.load .double 5#5 10#5 0#64) 4,
   scalar (.load .double 29#5 11#5 0#64) 4,
   scalar (.add 5#5 5#5 29#5) 2,
   .core (.sltu 30#5 5#5 29#5),
   scalar (.load .double 6#5 10#5 8#64) 4,
   scalar (.load .double 29#5 11#5 8#64) 4,
   scalar (.add 6#5 6#5 29#5) 2,
   .core (.sltu 31#5 6#5 29#5),
   scalar (.add 6#5 6#5 30#5) 2,
   .core (.sltu 30#5 6#5 30#5),
   scalar (.or 30#5 30#5 31#5) 4,
   scalar (.load .double 7#5 10#5 16#64) 4,
   scalar (.load .double 29#5 11#5 16#64) 4,
   scalar (.add 7#5 7#5 29#5) 2,
   .core (.sltu 31#5 7#5 29#5),
   scalar (.add 7#5 7#5 30#5) 2,
   .core (.sltu 30#5 7#5 30#5),
   scalar (.or 30#5 30#5 31#5) 4,
   scalar (.load .double 28#5 10#5 24#64) 4,
   scalar (.load .double 29#5 11#5 24#64) 4,
   scalar (.add 28#5 28#5 29#5) 2,
   .core (.sltu 31#5 28#5 29#5),
   scalar (.add 28#5 28#5 30#5) 2,
   .core (.sltu 30#5 28#5 30#5),
   scalar (.or 30#5 30#5 31#5) 4]

def subtractCode : List Op :=
  [scalar (.load .double 29#5 12#5 0#64) 4,
   .core (.sltu 31#5 5#5 29#5),
   .core (.core (.core (.sub 14#5 5#5 29#5))),
   scalar (.load .double 29#5 12#5 8#64) 4,
   .core (.sltu 10#5 6#5 29#5),
   .core (.core (.core (.sub 15#5 6#5 29#5))),
   .core (.sltu 11#5 15#5 31#5),
   .core (.core (.core (.sub 15#5 15#5 31#5))),
   scalar (.or 31#5 10#5 11#5) 4,
   scalar (.load .double 29#5 12#5 16#64) 4,
   .core (.sltu 10#5 7#5 29#5),
   .core (.core (.core (.sub 16#5 7#5 29#5))),
   .core (.sltu 11#5 16#5 31#5),
   .core (.core (.core (.sub 16#5 16#5 31#5))),
   scalar (.or 31#5 10#5 11#5) 4,
   scalar (.load .double 29#5 12#5 24#64) 4,
   .core (.sltu 10#5 28#5 29#5),
   .core (.core (.core (.sub 17#5 28#5 29#5))),
   .core (.sltu 11#5 17#5 31#5),
   .core (.core (.core (.sub 17#5 17#5 31#5))),
   scalar (.or 31#5 10#5 11#5) 4]

def selectCode : List Op :=
  [.core (.sltu 10#5 30#5 31#5),
   scalar (.addi 10#5 10#5 (-1#64)) 2,
   scalar (.xor 11#5 14#5 5#5) 4,
   scalar (.and 11#5 11#5 10#5) 2,
   scalar (.xor 5#5 5#5 11#5) 4,
   scalar (.xor 11#5 15#5 6#5) 4,
   scalar (.and 11#5 11#5 10#5) 2,
   scalar (.xor 6#5 6#5 11#5) 4,
   scalar (.xor 11#5 16#5 7#5) 4,
   scalar (.and 11#5 11#5 10#5) 2,
   scalar (.xor 7#5 7#5 11#5) 4,
   scalar (.xor 11#5 17#5 28#5) 4,
   scalar (.and 11#5 11#5 10#5) 2,
   scalar (.xor 28#5 28#5 11#5) 4]

def finishCode : List Op :=
  [scalar (.store .double 5#5 13#5 0#64) 4,
   scalar (.store .double 6#5 13#5 8#64) 4,
   scalar (.store .double 7#5 13#5 16#64) 4,
   scalar (.store .double 28#5 13#5 24#64) 4,
   scalar (.addi 10#5 0#5 0#64) 2,
   scalar .ret 2]

def code : List Op := addCode ++ subtractCode ++ selectCode ++ finishCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem code_exact : instructions.mapM Crypto.AES128CTR.RISCV64.decodeChunk = some code := by
  decide +kernel

end Crypto.Ed25519.ScalarAdd.RISCV64
