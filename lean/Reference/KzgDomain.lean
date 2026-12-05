import Reference.KzgRootsOfUnity

set_option autoImplicit false

namespace Crypto.Kzg.Domain

open Crypto.Kzg.FrSub (ScalarBytes)
open EthLib.Cryptography.Kzg (rootsOfUnityBrp)

/-- The 4096 roots in upstream bit-reversed order, in the caller's Montgomery layout. -/
def reference : Array ScalarBytes :=
  (rootsOfUnityBrp 4096).map Crypto.Kzg.FrInverse.encode

end Crypto.Kzg.Domain
