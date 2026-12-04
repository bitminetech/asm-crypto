import Reference.AES128GHASH

open AES128GHASH

-- The GHASH input block and hash subkey from the all-zero AES-GCM example.
set_option maxRecDepth 4096 in
example : ethUpdate 0 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128
    ⟨#[0x03, 0x88, 0xda, 0xce, 0x60, 0xb6, 0xa3, 0x92,
       0xf3, 0x28, 0xc2, 0xb9, 0x71, 0xb2, 0xfe, 0x78]⟩ =
    0x5e2ec746917062882c85b0685353deb7#128 := by decide +kernel

set_option maxRecDepth 4096 in
example : ethUpdate 0 0x80000000000000000000000000000000#128
    ⟨#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩ =
    0x100102030405060708090a0b0c0d0e0f#128 := by decide +kernel

example : ethUpdate 0x1234#128 0 ByteArray.empty = 0x1234#128 := rfl
