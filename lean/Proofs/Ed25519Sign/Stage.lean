namespace Crypto.Ed25519.Sign

inductive Stage where
  | expand
  | publicMultiply
  | publicEncode
  | nonceHash
  | nonceReduce
  | nonceMultiply
  | nonceEncode
  | challengeHash
  | challengeReduce
  | challengeMultiply
  | unscale
  | scalarAdd
  deriving DecidableEq

end Crypto.Ed25519.Sign
