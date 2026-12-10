import Models.Ed25519FeMulImage
import Proofs.X25519Mul.X86Program

namespace Crypto.Ed25519.FeMul.X86_64

open X86
open Crypto.X25519.MulA24.X86_64 (decodeChunk mov)
open Crypto.X25519.Mul.X86_64 (entry product scaledHigh addLow foldTop foldLast stores exit)

def argumentPermutation : List Instr := [mov .rax .rdi, mov .rdi .rdx, mov .rdx .rsi, mov .rsi .rax]

def program : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩] ++ argumentPermutation ++ entry.drop 1 ++
    product ++ scaledHigh ++ addLow ++ foldTop ++ foldLast ++ stores ++
    [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Ed25519.FeMul.X86_64
