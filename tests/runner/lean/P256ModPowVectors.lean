import Proofs.P256ModPow.Executable

open Crypto.P256.ModPow (executableBytes)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

example : ofLE (executableBytes (toLE 32 0x1)
    (toLE 32 0x0) (toLE 32 0x0)) = 0x0 := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0x1)
    (toLE 32 0x0) (toLE 32 0x1)) = 0x0 := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0x1)
    (toLE 32 0x0) (toLE 32 0x2)) = 0x0 := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0x1)
    (toLE 32 0x0) (toLE 32 0x3)) = 0x0 := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0x11)
    (toLE 32 0x1) (toLE 32 0xff)) = 0x1 := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0x1000000000000000d)
    (toLE 32 0x7ae5d1af519b83cd) (toLE 32 0x7f)) = 0x469a63dfeb5b4a9f := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0x100000000000000000000000000000000000000000000001b)
    (toLE 32 0x64b5ae2602ecd101ac81e7f80a82e33caf35c905d16af2a) (toLE 32 0x39137f7356e5d886c651d34b0db1a963af5bb76ba5ab40a1b5014e858ca1fef0)) = 0x5d04eaaf6aca0e80fc673ee4dc7ed481d403c9d933b256bb := by
  decide +kernel

example : ofLE (executableBytes (toLE 32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff43)
    (toLE 32 0xc85766657cb0be81a9d82fde1593f7ed70ef095b5c4172b474301c1ddacc5bd9) (toLE 32 0xb9e2296ebbc5ad6fca6d2565b6b36cfdbb04ad4c2366af1441116ef1f71bf055)) = 0x3f3e74f9db4bd0ed4e85c6edc2b6e2c94b58044f31eca075eb263c5e40d64702 := by
  decide +kernel
