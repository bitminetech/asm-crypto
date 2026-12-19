import Proofs.BlsFastVerify.X86Image
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsFastVerify.X86_64

open Crypto.BlsFastVerify.Image
open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)

def enter := callerEnter 200#64 7
def capture : List Instr :=
  [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8]
def clear : List Instr := [⟨.mov .q (.mem (fromReg .r14)) (.imm 0),7⟩]

def aggregateArgs : List Instr :=
  [move .r15 .rsp,move .rdi .rbx,⟨.lea .q .rsi (fromReg .r15),3⟩]
def test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def gate : List Instr := [test,⟨.jcc .ne 39,2⟩]
def compressArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15),3⟩,⟨.lea .q .rsi (fromReg .r15 144),7⟩]
def coreArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 144),7⟩,move .rsi .rbp,move .rdx .r12,move .rcx .r13,move .r8 .r14]
def release := returnCode 200#64 7
def call (site delta : Int) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (delta-site-5))),5⟩

def code := enter ++ capture ++ clear ++ aggregateArgs ++ [call 48 x86AggregateDelta] ++ gate ++
  compressArgs ++ [call 68 x86CompressDelta] ++ coreArgs ++ [call 92 x86CoreDelta] ++ release

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some code := by
  cases adx <;> decide +kernel

#print axioms exact_code

end Crypto.BlsFastVerify.X86_64
