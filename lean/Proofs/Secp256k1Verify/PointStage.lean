import Proofs.Secp256k1Verify.Sites

namespace Crypto.Secp256k1.Verify

inductive Stage where
  | normalize | generator | peer | combine
  deriving DecidableEq

def pointSite : Stage → Fin 13
  | .generator => 9
  | .peer => 10
  | .combine => 11
  | .normalize => 12

def Stage.left : Stage → BitVec 64
  | .generator => 96
  | .peer => 0
  | .combine => 192
  | .normalize => 384

def Stage.right : Stage → BitVec 64
  | .generator => 672
  | .peer => 704
  | .combine => 288
  | .normalize => 480

def Stage.dst : Stage → BitVec 64
  | .generator => 192
  | .peer => 288
  | .combine => 384
  | .normalize => 480

end Crypto.Secp256k1.Verify
