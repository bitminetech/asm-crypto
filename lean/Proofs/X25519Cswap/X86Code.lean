import Models.X25519CswapImage
import Proofs.Poly1305.X86MacFragments

namespace Crypto.X25519Cswap.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.Keccak256 (byteLength decodeSequence)

def swapWord (offset : Nat) : List Instr :=
  let off := BitVec.ofNat 64 offset
  let width := if offset = 0 then 3 else 4
  [loadWord .rax .rdi off width, loadWord .rcx .rsi off width,
    ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩,
    ⟨.bin .xor .q (.reg .r8) (.reg .rcx), 3⟩,
    ⟨.bin .and .q (.reg .r8) (.reg .rdx), 3⟩,
    ⟨.bin .xor .q (.reg .rax) (.reg .r8), 3⟩,
    ⟨.bin .xor .q (.reg .rcx) (.reg .r8), 3⟩,
    ⟨.mov .q (.mem (fromReg .rdi off)) (.reg .rax), width⟩,
    ⟨.mov .q (.mem (fromReg .rsi off)) (.reg .rcx), width⟩]

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def code : List Instr :=
  [0, 8, 16, 24].flatMap swapWord ++ [zeroStatus, ⟨.ret, 1⟩]

def decoded := decodeSequence Crypto.Poly1305.X86_64.decodeChunk Instr.len (byteLength instructions) 0 instructions

theorem image_decodes : instructions.mapM Crypto.Poly1305.X86_64.decodeChunk = some code := by
  decide +kernel

theorem image_length : byteLength instructions = 123 := by decide +kernel

end Crypto.X25519Cswap.X86_64
