import Reference.BlsFp2Sqrt

open Crypto.BlsFp2Sqrt (reference)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

example : reference ⟨toLE 48 0x0, toLE 48 0x0⟩ =
    some (0x0, 0x0) := by decide +kernel

example : reference ⟨toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd, toLE 48 0x0⟩ =
    some (0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd, 0x0) := by decide +kernel

example : reference ⟨toLE 48 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae, toLE 48 0x0⟩ =
    some (0x0, 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae) := by decide +kernel

example : reference ⟨toLE 48 0x0, toLE 48 0x11ebab9dbb81e28c6cf28d7901622c038b256521ed1f9bcb57605e0db0ddbb51b93c0018d6c40005321300000006554f⟩ =
    some (0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae, 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae) := by decide +kernel

example : reference ⟨toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd, toLE 48 0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd⟩ =
    none := by decide +kernel

example : reference ⟨toLE 48 0xde0f8777c82e0857dde005a606d6b999e7c71f069ece0514f7823c40df41de886840025e97c0007ee1d00000009aaa1, toLE 48 0x9d645513d83de7e8ec9733bbf78ab2fb1d37ebee6ba24d7478fe97a6b0a807f53cc0032fc34000aaa270000000cfff3⟩ =
    some (0x815664c7dfe040dde291a3d41e980d3d951e663066576f40fd0749345d33ad2656fffe5da8ffffa87ebfffffff9555c, 0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae) := by decide +kernel
