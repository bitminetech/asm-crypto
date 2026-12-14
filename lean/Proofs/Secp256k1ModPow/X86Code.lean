import Models.Secp256k1ModPowImage
import Proofs.X25519Invert.X86ExponentTable
import Proofs.X25519Invert.X86Copy
import Proofs.P256ModMul.X86ABI

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Poly1305.X86_64 (move)
open Crypto.X25519.Invert.X86_64 (copyPrefix selectLimb shiftByCL testLowBit)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x49, 0xff, 0xcd] then some ⟨.un .dec .q (.reg .r13), 3⟩
  else if bytes == #[0x79, 0x91] then some ⟨.jcc .ns (-111#64), 2⟩
  else Crypto.X25519.Invert.X86_64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

def stackChange (op : BinKind) : Instr := ⟨.bin op .q (.reg .rsp) (.imm 104), 4⟩
def counterInit : Instr := ⟨.mov .d (.reg .r13) (.imm 255), 6⟩

def copyBase : List Instr := copyPrefix .rdi .rsp 0 0 (fun i => if i = 0 then 3 else 4)
  (fun i => if i = 0 then 4 else 5) 4

def copyOne : List Instr := copyPrefix .r12 .rsp 40 32 (fun _ => 5) (fun _ => 5) 4

def enter : List Instr := Crypto.P256.ModMul.X86_64.pushCode ++
  [stackChange .sub, move .rbx .rcx, move .rbp .rsi, move .r12 .rdx] ++ copyBase ++ copyOne ++ [counterInit]

def leaAccumulator (dst : GPR) : Instr := ⟨.lea .q dst {base := some .rsp, disp := 32}, 5⟩
def leaSquare (dst : GPR) : Instr := ⟨.lea .q dst {base := some .rsp, disp := 64}, 5⟩
def prepare (square : Bool) : List Instr :=
  [if square then leaAccumulator .rdi else leaSquare .rdi,
    if square then leaAccumulator .rsi else move .rsi .rsp, move .rdx .r12,
    if square then leaSquare .rcx else leaAccumulator .rcx]

def square : Instr := ⟨.call (.rel (BitVec.ofNat 64 (multiplierOffset - 126))), 5⟩
def multiply : Instr := ⟨.call (.rel (BitVec.ofNat 64 (multiplierOffset - 209))), 5⟩

def exponentOperand : Ea := {base := some .rbp, index := some .rax, scale := .s8}
def exponentLoad : Instr := ⟨.mov .q (.reg .rax) (.mem exponentOperand), 5⟩
def countMove : Instr := ⟨.mov .d (.reg .rcx) (.reg .r13), 3⟩
def skip : Instr := ⟨.jcc .e 21#64, 2⟩
def examineBit : List Instr := [move .rax .r13, selectLimb, exponentLoad, countMove, shiftByCL, testLowBit, skip]

def decrement : Instr := ⟨.un .dec .q (.reg .r13), 3⟩
def continueRound : Instr := ⟨.jcc .ns (-111#64), 2⟩
def latch : List Instr := [decrement, continueRound]

def leave : List Instr := copyPrefix .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 ++
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, stackChange .add] ++ Crypto.P256.ModMul.X86_64.restore

def saveSquare := copyPrefix .rsp .rsp 64 32 (fun _ => 5) (fun _ => 5) 4

def code : List Instr := enter ++ prepare true ++ [square] ++ saveSquare ++ examineBit ++ prepare false ++ [multiply] ++ latch ++ leave

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem layout : instructions.mapM decodeChunk = some code ∧
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow
      0 instructions [(121, multiplierOffset), (204, multiplierOffset)] 265 = true := by
  decide +kernel

end Crypto.Secp256k1.ModPow.X86_64
