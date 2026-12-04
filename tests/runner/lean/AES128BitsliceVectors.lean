import Reference.AES128Bitslice

open Crypto.Reference (aes128Bitslice AES128BitsliceState)

private def blocks : AES128BitsliceState :=
  (#v[0x0000000000008001#64, 0x0000000000000200#64, 0#64, 0x0100000000000000#64,
    0#64, 0#64, 0#64, 0x8000000000000000#64]).get

private def planes : AES128BitsliceState :=
  (#v[0x0000000080000001#64, 0x0000000000000200#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0x8000000000000002#64]).get

example : ∀ i, aes128Bitslice false blocks i = planes i := by decide +kernel
example : ∀ i, aes128Bitslice true planes i = blocks i := by decide +kernel
