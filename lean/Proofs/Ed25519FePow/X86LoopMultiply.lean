import Proofs.Ed25519FePow.X86LoopProbe
import Proofs.Ed25519PublicKey.X86CallerPowerMultiply

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.X86_64 (PowerMultiplyMemoryFor BoundPowerMultiply powerMultiplyStart
  callerPowerMultiply_fromCheckedText)

theorem multiply_from_memory {product base auth s} (input : PowerMultiplyMemoryFor powerImage base auth s)
    (pc : s.rip = base + BitVec.ofNat 64 (powerMultiplyStart product)) (live : s.ms = none) :
    BoundPowerMultiply powerImage product base auth s :=
  callerPowerMultiply_fromCheckedText input (by cases product <;> decide +kernel)
    (by cases product <;> decide +kernel) (by cases product <;> decide +kernel) pc live

end Crypto.Ed25519.FePow.X86_64
