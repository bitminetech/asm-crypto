import Reference.P256ModMul

open Crypto.P256.ModMul
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 20000

example : ofLE (referenceBytes (toLE 32 0x1) (toLE 32 0x0)
    (toLE 32 0x0)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x3) (toLE 32 0x2)
    (toLE 32 0x2)) = 0x1 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x11) (toLE 32 0x10)
    (toLE 32 0x10)) = 0x1 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff) (toLE 32 0x0)
    (toLE 32 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffe)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff) (toLE 32 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffe)
    (toLE 32 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffe)) = 0xfffffffe00000003fffffffd0000000200000001fffffffe0000000300000000 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551) (toLE 32 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc63254f)
    (toLE 32 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc63254e)) = 0x44e26535b6228b742fd44418b642cae2e76bc1f245d76114ed332047afd2a034 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 32 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe)
    (toLE 32 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe)) = 0x1 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43) (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff42)
    (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff41)) = 0x9fd4a7f529fd4a7f529fd4a7f529fd4a7f529fd4a7f529fd4a7f529fd4a7f4b4 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x1000000000000000d) (toLE 32 0x10000000000000001)
    (toLE 32 0x10000000000000007)) = 0xf99bf3b3cfebc770 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0x100000000000000000000000000000000000000000000001b) (toLE 32 0x800000000000000000000000000000000000000000000013)
    (toLE 32 0x1000000000000000000000000000000000000000000000019)) = 0xefd8ab5e76b1b0a2ed097b425ed097b425ed097b425ed0b1 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f) (toLE 32 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2d)
    (toLE 32 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2c)) = 0xba6e961e7ff51599a9a8908f83b04c4a6c2cd7f928dbc21b115036b23270a640 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 32 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141) (toLE 32 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd036413f)
    (toLE 32 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd036413e)) = 0x1b7336505b7d9d7538fb2486eede0435c0fca9859173284046d2f6b4f27f3a3f := by
  decide +kernel
