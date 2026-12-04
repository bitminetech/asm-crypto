import Reference.BlsFpMul

open Crypto.BlsFpMul
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 20000

example : ofLE (referenceBytes (toLE 48 0x0) (toLE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 48 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (toLE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)) = 0x14fec701e8fb0ce9ed5e64273c4f538b1797ab1458a88de9343ea97914956dc87fe11274d898fafbf4d38259380b481f := by
  decide +kernel

example : ofLE (referenceBytes (toLE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab) (toLE 48 0x1)) = 0x0 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa) (toLE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)) = 0x14fec701e8fb0ce9ed5e64273c4f538b1797ab1458a88de9343ea97914956dc87fe11274d898fafbf4d38259380b4820 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd) (toLE 48 0x1)) = 0x1 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 48 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab) (toLE 48 0xd0088f51cbff34d258dd3db21a5d66bb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd555)) = 0xdd6401bd4d61795352d5f1da2cfe54dbf0b95d53e3c9f8366c0c581cbb267215477d240fcc92b807ddc14f121533b17 := by
  decide +kernel

example : ofLE (referenceBytes (toLE 48 0xe44528d580d73d4060f35a2ddf80de3bfed9479ca477b4b1) (toLE 48 0xf8f1b1e7d908b6bb4836a7f5c402e3aee81cd3bdbf905)) = 0x18f486feb361595d0c74d832fea6de1fb5536d305c74ed211b341c4febd43f4b5b6bf02f47a688872fdea0dd6c306cf2 := by
  decide +kernel
