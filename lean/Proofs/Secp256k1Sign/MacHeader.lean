import Proofs.Secp256k1Sign.MacBuffer
namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)

/-- Only the seed and retry updates write the separator dynamically.
    The initial ARM and x86 seed has already written its zero byte. -/
inductive HeaderKind where
  | initial | update | value
  deriving DecidableEq

def HeaderKind.lengthWord (kind : HeaderKind) (n : BitVec 64) : BitVec 64 :=
  match kind with
  | .initial => 97
  | .update => n
  | .value => 32

def prepareMac (kind : HeaderKind) (m : Memory) (sp sep n : BitVec 64) : Memory :=
  let m' := if kind = .update then m.write8 (sp + 120#64) (sep.setWidth 8) else m
  (m'.write64 (sp + 80#64) (kind.lengthWord n)).write64 (sp + 192#64) 200#64

end Crypto.Secp256k1.Sign
