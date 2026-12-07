import EthLib.Base.ByteOrder

namespace Crypto.P256.PointLoad

open EthLib.Base.ByteOrder (ofBE toLE)

/-- The P-256 field prime and coefficient from NIST SP 800-186, §3.2.1.3. -/
def prime : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

def coefficient : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

def coordinates (bytes : Vector UInt8 65) : Nat × Nat :=
  (ofBE ((bytes.toList.drop 1).take 32), ofBE (bytes.toList.drop 33))

def onCurve (x y : Nat) : Bool :=
  y ^ 2 % prime == (x ^ 3 + (prime - (3 * x) % prime) + coefficient) % prime

def fieldBytes (x : Nat) : Vector UInt8 32 := toLE 32 ((x * 2 ^ 256) % prime)

/-- Parse SEC 1 §2.3.4 uncompressed bytes and return projective
coordinates in the library's little-endian Montgomery representation. -/
def reference (bytes : Vector UInt8 65) : Option (Vector UInt8 96) :=
  let (x, y) := coordinates bytes
  if bytes[0] == 4 && decide (x < prime) && decide (y < prime) && onCurve x y then
    some (fieldBytes x ++ fieldBytes y ++ fieldBytes 1)
  else
    none

end Crypto.P256.PointLoad
