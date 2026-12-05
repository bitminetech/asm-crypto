import Reference.BlsFpFromBytes

open Crypto.BlsFpFromBytes (reference status)
open EthLib.Base.ByteOrder (toBE toLE)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1024

example : reference (toBE 48 0x0) =
    some (toLE 48 0x0) := by
  decide +kernel

example : reference (toBE 48 0x1) =
    some (toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd) := by
  decide +kernel

example : reference (toBE 48 0x2) =
    some (toLE 48 0x11ebab9dbb81e28c6cf28d7901622c038b256521ed1f9bcb57605e0db0ddbb51b93c0018d6c40005321300000006554f) := by
  decide +kernel

example : reference (toBE 48 0x123456789abcdef0123456789abcdef) =
    some (toLE 48 0x13a5fcc1f3bf0b62fa98ca323a1fb9d28d4c16e2fba06762269948ddafa0c26c90e1b68cdca66c0acd67720292819679) := by
  decide +kernel

example : reference (toBE 48 0x102030405060708090a0b0c0d0e0f10000000000000000000000000000000000000000000000000000000000000) =
    some (toLE 48 0xd338b3a44eaa9ea4aa75c22f64f7f9d2d96c4cd5495fe8e4b0a358a167107c520f70a3406774c1f16f2d229df2cfd48) := by
  decide +kernel

example : reference (toBE 48 0xd0088f51cbff34d258dd3db21a5d66bb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd555) =
    some (toLE 48 0x20559931f7f8103778a468f507a6034f6547998c1995dbd03f41d24d174ceb4995bfff976a3fffea1fafffffffe5557) := by
  decide +kernel

example : reference (toBE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaa9) =
    some (toLE 48 0x815664c7dfe040dde291a3d41e980d3d951e663066576f40fd0749345d33ad2656fffe5da8ffffa87ebfffffff9555c) := by
  decide +kernel

example : reference (toBE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa) =
    some (toLE 48 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae) := by
  decide +kernel

example : reference (toBE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab) = none ∧ status (toBE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab) = 10#64 := by
  decide +kernel

example : reference (toBE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaac) = none ∧ status (toBE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaac) = 10#64 := by
  decide +kernel

example : reference (toBE 48 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = none ∧ status (toBE 48 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = 10#64 := by
  decide +kernel

example : reference (toBE 48 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = none ∧ status (toBE 48 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) = 10#64 := by
  decide +kernel
