import Reference.BlsFpInverse

open Crypto.BlsFpInverse (reference)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1024

example : reference (toLE 48 0x0) =
    toLE 48 0x0 := by decide +kernel

example : reference (toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd) =
    toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd := by decide +kernel

example : reference (toLE 48 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae) =
    toLE 48 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae := by decide +kernel

example : reference (toLE 48 0x1) =
    toLE 48 0x11988fe592cae3aa9a793e85b519952d67eb88a9939d83c08de5476c4c95b6d50a76e6a609d104f1f4df1f341c341746 := by decide +kernel

example : reference (toLE 48 0xde0f8777c82e0857dde005a606d6b999e7c71f069ece0514f7823c40df41de886840025e97c0007ee1d00000009aaa1) =
    toLE 48 0x18a82b8824803b42a614ce0162fa175ec03efa7472742996b9e369ddc06317010dc400030ce6aaab4e02555555561c71 := by decide +kernel

example : reference (toLE 48 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa) =
    toLE 48 0x8688204a6b502efb0a269308e3217a9fc8bc2db5fe78efed94b8b34aa1b3f4f14351958a782fb0dc51fe0cbe3cb9365 := by decide +kernel
