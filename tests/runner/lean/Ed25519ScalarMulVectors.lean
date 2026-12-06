import Reference.P256ModMul

open Crypto.P256.ModMul (referenceBytes)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 20000

-- Expected residues use Python modular inversion of 2^256.

example : ofLE (referenceBytes (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed)
    (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 32 0x0)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed)
    (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 32 0x1)) = 0x6249390d9016e7c9eb18abc7005c9415ce933740bb8278990ab96761f96c6ca := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed)
    (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ec)) = 0x9db6c6f26fe9183614e75438ffa36beb7f5c66a973f754cc766cca43d5f0d23 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed)
    (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed) (toLE 32 0x1)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed)
    (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ee) (toLE 32 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ec)) = 0x6249390d9016e7c9eb18abc7005c9415ce933740bb8278990ab96761f96c6c9 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x3)
    (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 32 0x2)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x8000000000000000000000000000000000000000000000000000000000000001)
    (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 32 0x8000000000000000000000000000000000000000000000000000000000000000)) = 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  decide +kernel
