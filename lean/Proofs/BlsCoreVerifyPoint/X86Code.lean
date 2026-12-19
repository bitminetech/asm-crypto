import Proofs.BlsCoreVerifyPoint.X86Image
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsCoreVerifyPoint.X86_64

open Crypto.BlsCoreVerifyPoint.Image
open X86
open Crypto.Poly1305.X86_64 (callerEnter loadWord saveWord)
open Crypto.KzgBitReversal.X86_64 (move immediate)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord)
open Crypto.ChaCha20.X86_64 (fromReg)

def enter := callerEnter 24#64 4
def capture : List Instr :=
  [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8]
def clear : List Instr := [⟨.mov .q (.mem (fromReg .r14)) (.imm 0),7⟩]
def parseArgs : List Instr := [move .rdi .r12,⟨.lea .q .rsi (fromReg .r13 152),7⟩]
def test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def groupArgs : List Instr :=
  [⟨.lea .q .rdi (fromReg .r13 152),7⟩,⟨.lea .q .rsi (fromReg .rsp),4⟩]
def readTest : Instr := ⟨.bin .cmp .q (.mem (fromReg .rsp)) (.imm 0),5⟩
def startKey : List Instr := [⟨.lea .q .rcx (fromReg .rbx),3⟩,⟨.lea .q .rdx (fromReg .r13 440),7⟩]
def copyStep : List Instr := [loadWord .rax .rcx 0 3,saveWord .rdx 0 .rax 3,
  ⟨.lea .q .rcx (fromReg .rcx 8),4⟩,⟨.lea .q .rdx (fromReg .rdx 8),4⟩]
def copyKey := (List.replicate 18 copyStep).flatten
def negArgs : List Instr := [⟨.lea .q .rdi (fromReg .r13 440),7⟩,⟨.lea .q .rsi (fromReg .r13 440),7⟩]
def hashArgs : List Instr :=
  [move .rdi .rbp,⟨.lea .q .rsi {ripRel := true,disp := BitVec.ofInt 64 (x86DstDelta-378)},7⟩,
    ⟨.lea .q .rdx (fromReg .r13 880),7⟩,⟨.lea .q .rcx (fromReg .r13 584),7⟩]
def startGenerator : List Instr :=
  [⟨.lea .q .r15 {ripRel := true,disp := BitVec.ofInt 64 (x86GeneratorDelta-413)},7⟩,
   ⟨.lea .q .rcx (fromReg .r15),3⟩,⟨.lea .q .rdx (fromReg .r13 8),4⟩]
def copyGenerator := (List.replicate 12 copyStep).flatten
def startOne : List Instr :=
  [⟨.lea .q .rcx {ripRel := true,disp := BitVec.ofInt 64 (x86OneDelta-595)},7⟩,
   ⟨.lea .q .rdx (fromReg .r13 104),4⟩]
def copyOne := ((List.range 6).map copyOneWord).flatten
def pairArgs : List Instr := [⟨.mov .q (.mem (fromReg .r13)) (.imm 2),8⟩,
    move .rdi .r13,⟨.lea .q .rsi (fromReg .r13 880),7⟩,move .rdx .r14]
def release := returnCode 24#64 4
def call (site delta : Int) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (delta-site-5))),5⟩

def code := enter ++ capture ++ clear ++ parseArgs ++
  [call 46 x86UncompressDelta,test,⟨.jcc .ne 611,6⟩] ++
  groupArgs ++ [call 71 x86SubgroupDelta,readTest,⟨.jcc .e 584,6⟩] ++
  startKey ++ copyKey ++ negArgs ++ [call 363 x86NegDelta] ++ hashArgs ++
  [call 392 x86HashDelta,test,⟨.jcc .ne 265,6⟩] ++ startGenerator ++ copyGenerator ++
  startOne ++ copyOne ++ pairArgs ++ [call 666 x86PairingDelta] ++ release

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some code := by
  cases adx <;> decide +kernel

#print axioms exact_code

end Crypto.BlsCoreVerifyPoint.X86_64
