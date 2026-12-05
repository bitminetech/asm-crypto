import Models.P256ModPowImage
import Proofs.X25519Invert.X86ExponentTable
import Proofs.X25519Invert.X86Copy
import Proofs.P256ModMul.X86ABI

namespace Crypto.P256.ModPow.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Poly1305.X86_64 (move)
open Crypto.X25519.Invert.X86_64 (copyPrefix selectLimb shiftByCL testLowBit)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x49, 0xff, 0xcd] then some ⟨.un .dec .q (.reg .r13), 3⟩
  else if bytes == #[0x79, 0xb9] then some ⟨.jcc .ns (-71#64), 2⟩
  else Crypto.X25519.Invert.X86_64.decodeChunk bytes

def decoded := decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

def stackChange (op : BinKind) : Instr := ⟨.bin op .q (.reg .rsp) (.imm 72), 4⟩
def counterInit : Instr := ⟨.mov .d (.reg .r13) (.imm 255), 6⟩

def copyBase : List Instr := copyPrefix .rsi .rsp 0 0 (fun i => if i = 0 then 3 else 4)
  (fun i => if i = 0 then 4 else 5) 4

def copyOne : List Instr := copyPrefix .r12 .rsp 40 32 (fun _ => 5) (fun _ => 5) 4

def enter : List Instr := Crypto.P256.ModMul.X86_64.pushCode ++
  [stackChange .sub, move .rbx .rdi, move .rbp .rdx, move .r12 .rcx] ++ copyBase ++ copyOne ++ [counterInit]

def leaAccumulator (dst : GPR) : Instr := ⟨.lea .q dst {base := some .rsp, disp := 32}, 5⟩
def prepare (square : Bool) : List Instr :=
  [leaAccumulator .rdi, leaAccumulator .rsi,
    if square then leaAccumulator .rdx else move .rdx .rsp, move .rcx .r12]

def square : Instr := ⟨.call (.rel (BitVec.ofNat 64 (multiplierOffset - 126))), 5⟩
def multiply : Instr := ⟨.call (.rel (BitVec.ofNat 64 (multiplierOffset - 169))), 5⟩

def exponentOperand : Ea := {base := some .rbp, index := some .rax, scale := .s8}
def exponentLoad : Instr := ⟨.mov .q (.reg .rax) (.mem exponentOperand), 5⟩
def countMove : Instr := ⟨.mov .d (.reg .rcx) (.reg .r13), 3⟩
def skip : Instr := ⟨.jcc .e 21#64, 2⟩
def examineBit : List Instr := [move .rax .r13, selectLimb, exponentLoad, countMove, shiftByCL, testLowBit, skip]

def decrement : Instr := ⟨.un .dec .q (.reg .r13), 3⟩
def continueRound : Instr := ⟨.jcc .ns (-71#64), 2⟩
def latch : List Instr := [decrement, continueRound]

def leave : List Instr := copyPrefix .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 ++
  [stackChange .add] ++ Crypto.P256.ModMul.X86_64.restore

def code : List Instr := enter ++ prepare true ++ [square] ++ examineBit ++ prepare false ++ [multiply] ++ latch ++ leave

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem layout : instructions.mapM decodeChunk = some code ∧
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow
      0 instructions [(121, multiplierOffset), (164, multiplierOffset)] 223 = true := by
  decide +kernel

end Crypto.P256.ModPow.X86_64
