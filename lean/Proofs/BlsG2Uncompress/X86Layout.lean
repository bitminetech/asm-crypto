import Proofs.BlsG2Uncompress.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (callerEnter move)

private def atByte : Nat → List Instr → Option Instr
  | _, [] => none
  | 0, instr :: _ => some instr
  | offset + 1, instr :: rest =>
    if instr.len ≤ offset + 1 then atByte (offset + 1 - instr.len) rest else none

def instructionAt (adx : Bool) (offset : Nat) : Option Instr := atByte offset (code adx)

def capture : List Instr := callerEnter 408#64 7 ++ [move .rbx .rdi, move .rbp .rsi]

def readHeader : Instr := ⟨.movx .zero .d .b .r12 (.mem (fromReg .rbx)), 4⟩

def ReturnLane (success : Bool) : List Instr :=
  ⟨.mov .d (.reg .rax) (.imm (if success then 0 else 10)), 5⟩ :: returnCode 408#64 7

theorem capture_shape (adx : Bool) : (code adx).take 9 = capture := by cases adx <;> decide +kernel

theorem read_header_shape (adx : Bool) : instructionAt adx 0x17 = some readHeader := by
  cases adx <;> decide +kernel

theorem return_shape (adx : Bool) :
    ((code adx).drop 377).take 9 = ReturnLane true ∧ (code adx).drop 386 = ReturnLane false := by
  cases adx <;> decide +kernel

inductive CallSite where
  | parseHigh | parseLow | square | cube | add | sqrt | sign | negate
  deriving DecidableEq

def CallSite.offset : CallSite → Nat
  | .parseHigh => 0x27e
  | .parseLow => 0x298
  | .square => 0x2b2
  | .cube => 0x2cb
  | .add => 0x2e7
  | .sqrt => 0x2f9
  | .sign => 0x314
  | .negate => 0x5a7

def CallSite.delta (adx : Bool) : CallSite → Int
  | .parseHigh | .parseLow => if adx then ADX.x86FromBytesDelta else x86FromBytesDelta
  | .square => if adx then ADX.x86SquareDelta else x86SquareDelta
  | .cube => if adx then ADX.x86MulDelta else x86MulDelta
  | .add => if adx then ADX.x86AddDelta else x86AddDelta
  | .sqrt => if adx then ADX.x86SqrtDelta else x86SqrtDelta
  | .sign => if adx then ADX.x86SignBitDelta else x86SignBitDelta
  | .negate => if adx then ADX.x86NegDelta else x86NegDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

set_option maxHeartbeats 5000000 in
theorem relocated_calls (adx : Bool) (site : CallSite) :
    instructionAt adx site.offset = some (site.call adx) := by
  cases adx <;> cases site <;> decide +kernel

#print axioms capture_shape
#print axioms read_header_shape
#print axioms return_shape
#print axioms relocated_calls

end Crypto.BlsG2Uncompress.X86_64
