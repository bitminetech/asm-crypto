import Proofs.BlsG1Uncompress.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 30000

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (callerEnter move)

private def atByte : Nat → List Instr → Option Instr
  | _, [] => none
  | 0, instr :: _ => some instr
  | offset + 1, instr :: rest =>
    if instr.len ≤ offset + 1 then atByte (offset + 1 - instr.len) rest else none

def instructionAt (offset : Nat) : Option Instr := atByte offset code

def capture : List Instr := callerEnter 216#64 7 ++ [move .rbx .rdi, move .rbp .rsi]

def readHeader : Instr := ⟨.movx .zero .d .b .r12 (.mem (fromReg .rbx)), 4⟩

def ReturnLane (success : Bool) : List Instr :=
  ⟨.mov .d (.reg .rax) (.imm (if success then 0 else 10)), 5⟩ :: returnCode 216#64 7

theorem capture_shape : code.take 9 = capture := by decide +kernel
theorem read_header_shape : instructionAt 0x17 = some readHeader := by decide +kernel
theorem return_shape : (code.drop 245).take 9 = ReturnLane true ∧ code.drop 254 = ReturnLane false := by
  decide +kernel

inductive CallSite where
  | parse | square | cube | add | sqrt | sign | negate
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .parse => 0x18a
  | .square => 0x1a8
  | .cube => 0x1c1
  | .add => 0x1dd
  | .sqrt => 0x1ef
  | .sign => 0x20a
  | .negate => 0x290

def CallSite.delta : CallSite → Int
  | .parse => x86FromBytesDelta
  | .square | .cube => x86MulDelta
  | .add => x86AddDelta
  | .sqrt => x86SqrtDelta
  | .sign => x86SignBitDelta
  | .negate => x86NegDelta

def CallSite.call (site : CallSite) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta - site.offset - 5))), 5⟩

theorem relocated_calls (site : CallSite) : instructionAt site.offset = some site.call := by
  cases site <;> decide +kernel

end Crypto.BlsG1Uncompress.X86_64
