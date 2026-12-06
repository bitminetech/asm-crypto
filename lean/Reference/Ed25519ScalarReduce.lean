import EthLib.Base.ByteOrder

namespace Crypto.Ed25519.ScalarReduce

open EthLib.Base.ByteOrder (ofLE toLE)

def order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

def reference (input : Vector UInt8 64) : Vector UInt8 32 :=
  toLE 32 (ofLE input % order)

end Crypto.Ed25519.ScalarReduce
