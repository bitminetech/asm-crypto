import Models.BlsG1AddImage
import Proofs.BlsFp12Conjugate.X86Code
import Proofs.BlsG1Add.Plan
import Proofs.BlsG1Double.X86Code

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1Add.X86_64

open X86
open Crypto.BlsG1Double (Operation)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsG1Double.X86_64 (decodeChunk)

def capture : List Instr :=
  callerEnter 728#64 7 ++ [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx]

def address (reg : GPR) : Operand → Instr
  | .first i => ⟨.lea .q reg (fromReg .rbx (BitVec.ofNat 64 (48*i.val))), if i.val = 0 then 3 else 4⟩
  | .second i => ⟨.lea .q reg (fromReg .rbp (BitVec.ofNat 64 (48*i.val))), 4⟩
  | .temporary i =>
    let off := 48 * i.val
    ⟨.lea .q reg (fromReg .rsp (BitVec.ofNat 64 off)),
      if off = 0 then 4 else if off < 128 then 5 else 8⟩

def arguments (stage : Stage) : List Instr :=
  [address .rdi (.temporary stage.output), address .rsi stage.left, address .rdx stage.right]

def delta : Operation → Int
  | .add => x86AddDelta
  | .sub => x86SubDelta
  | .mul => x86MulDelta

def linkedCall (target : Int) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (target - offset - 5))), 5⟩

def call (stage : Stage) (offset : Nat) : Instr := linkedCall (delta stage.operation) offset

def operations : List Instr :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages x86Calls).flatten

def doubleArgs : List Instr := [address .rdi (.temporary 6), move .rsi .rbx]
def doubleCall : Instr := linkedCall x86DoubleDelta 792

def selectArgs : List Instr := [move .rdi .rbx, move .rsi .rbp, move .rdx .rsp]
def selectCall : Instr := linkedCall x86SelectDelta 806

def resultCopySetup : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp 576#64),8⟩,⟨.lea .q .rdx (fromReg .r12 0#64),4⟩]

def resultCopy : List Instr :=
  resultCopySetup ++ (List.replicate 18 Crypto.BlsFp12Conjugate.X86_64.copyWord).flatten

def release : List Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ :: returnCode 728#64 7

def wrapper : List Instr :=
  capture ++ operations ++ doubleArgs ++ [doubleCall] ++ selectArgs ++ [selectCall] ++ resultCopy ++ release

theorem exact_wrapper : x86Instructions.mapM decodeChunk = some wrapper := by
  decide +kernel

end Crypto.BlsG1Add.X86_64
