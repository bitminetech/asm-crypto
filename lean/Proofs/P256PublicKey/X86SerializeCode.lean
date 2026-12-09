import Proofs.P256PublicKey.X86AffineOutside

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

def coordinateSource (off : Nat) : List Instr :=
  [loadWord .r8 .rsp (BitVec.ofNat 64 off) 8,
   loadWord .r9 .rsp (BitVec.ofNat 64 (off + 8)) 8,
   loadWord .r10 .rsp (BitVec.ofNat 64 (off + 16)) 8,
   loadWord .r11 .rsp (BitVec.ofNat 64 (off + 24)) 8]

def coordinateWord (r : GPR) (off : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg r), 3⟩, ⟨.bswap .q .rax, 3⟩,
   ⟨.mov .q (.mem (fromReg .rbp (BitVec.ofNat 64 off))) (.reg .rax), 4⟩]

def coordinateOutput (off : Nat) : List Instr :=
  coordinateWord .r11 off ++ coordinateWord .r10 (off + 8) ++
  coordinateWord .r9 (off + 16) ++ coordinateWord .r8 (off + 24)

def serializeCode : List Instr :=
  [⟨.mov .b (.mem (fromReg .rbp 0)) (.imm 4), 4⟩] ++
  coordinateSource 224 ++ coordinateOutput 1 ++ coordinateSource 256 ++ coordinateOutput 33 ++
  [⟨.mov .d (.reg .rax) (.imm 0), 5⟩]

theorem serialize_bytes : span 73 34 = serializeCode := by decide +kernel

end Crypto.P256.PublicKey.X86_64
