import Proofs.BlsFp12Frobenius.X86Forms
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return
import Proofs.BlsFpMul.X86Code

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.ChaCha20.X86_64 (relative fromReg)

def capture : List Instr := callerEnter 104#64 4 ++
  [mov .rbx .rsi, mov .rbp .rdi, ⟨.lea .q .r12 (relative (BitVec.ofInt 64 (x86PowersDelta - 27))), 7⟩,
   ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩]

def addresses : List Instr :=
  [⟨.lea .q .rax (relative (BitVec.ofInt 64 (x86PositionsDelta - 37))), 7⟩, positionLoad, degreeLoad,
   ⟨.lea .q .r8 {base := some .rbp, index := some .r14}, 5⟩,
   ⟨.lea .q .rcx (fromReg .r8), 3⟩, ⟨.lea .q .rdx (fromReg .rsp), 4⟩]

def copy : List Instr := (List.replicate 6 copyWord).flatten

def readyNegate : List Instr :=
  [⟨.lea .q .rdi {base := some .rbp, index := some .r14, disp := 48}, 5⟩, ⟨.lea .q .rsi (fromReg .rsp 48), 5⟩]

def callNegate : Instr := ⟨.call (.rel (BitVec.ofInt 64 (negDelta - x86NegateOffset - 5))), 5⟩

def scale : Instr := ⟨.imulr .q .rsi (.reg .r15) (some 96), 4⟩

def readyMultiply : List Instr :=
  [scale, ⟨.bin .add .q (.reg .rsi) (.reg .r12), 3⟩,
   ⟨.lea .q .rdx {base := some .rbx, index := some .r14}, 4⟩, ⟨.lea .q .rdi (fromReg .rsp), 4⟩]

def callMultiply : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86MultiplyDelta - x86MultiplyOffset - 5))), 5⟩

def count : List Instr :=
  [⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩, ⟨.bin .cmp .q (.reg .r13) (.imm 6), 4⟩, ⟨.jcc .b (-163), 6⟩]

def code : List Instr := capture ++ addresses ++ copy ++ readyNegate ++ [callNegate] ++
  readyMultiply ++ [callMultiply] ++ count ++ returnCode 104#64 4

set_option maxRecDepth 16000 in
theorem exact_code : selectedInstructions.mapM decodeChunk = some code := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

end Crypto.BlsFp12Frobenius.X86_64
