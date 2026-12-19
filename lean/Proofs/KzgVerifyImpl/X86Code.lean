import Proofs.KzgVerifyImpl.X86Image
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.Kzg.VerifyImpl.X86_64

open Crypto.KzgVerifyImpl.Image
open X86
open Crypto.Poly1305.X86_64 (callerEnter loadWord saveWord)
open Crypto.KzgBitReversal.X86_64 (move immediate)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord)
open Crypto.ChaCha20.X86_64 (fromReg)


def enter := callerEnter 8#64 4
def lea (d b : GPR) (off : BitVec 64) (len : Nat) : Instr := ⟨.lea .q d (fromReg b off),len⟩
def literal (d : GPR) (off : Int) : Instr := ⟨.lea .q d {ripRel := true,disp := BitVec.ofInt 64 off},7⟩
def capture := [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,lea .r13 .rbp 384 7]
def negY := [lea .rdi .rbp 320 7,lea .rsi .rbp 1256 7]
def canonY := [lea .rdi .rbp 1256 7,lea .rsi .rbp 352 7]
def copyStep : List Instr := [loadWord .rax .rcx 0 3,saveWord .rdx 0 .rax 3,
  lea .rcx .rcx 8 4,lea .rdx .rdx 8 4]
def startGenerator := [literal .rax (x86GeneratorDelta-75),lea .rcx .rax 0 3,lea .rdx .r13 8 4]
def copyGenerator := (List.replicate 12 copyStep).flatten
def copyOne := ((List.range 6).map copyOneWord).flatten
def startOne := [literal .rcx (x86OneDelta-257),lea .rdx .r13 104 4]
def genP := startGenerator ++ copyGenerator ++ startOne ++ copyOne
def mulP := [lea .rdi .r13 8 4,lea .rsi .rbp 352 7,lea .rdx .rbp 1256 7]
def addP := [lea .rdi .rbp 0 4,lea .rsi .rbp 1256 7,lea .rdx .r13 8 4]
def startTwist (site : Int) (off : BitVec 64) :=
  [literal .rax (x86TwistDelta-site-7),lea .rcx .rax 0 3,lea .rdx .r13 off 7]
def copyTwist := (List.replicate 24 copyStep).flatten
def startReal (site : Int) (off : BitVec 64) := [literal .rcx (x86OneDelta-site-7),lea .rdx .r13 off 7]
def zeros (off : BitVec 64) : List Instr :=
  [lea .rcx .r13 off 7,⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩] ++
    (List.replicate 6 [saveWord .rcx 0 .rax 3,lea .rcx .rcx 8 4]).flatten
def genH := startTwist 350 152 ++ copyTwist ++ startReal 703 344 ++ copyOne ++ zeros 392
def negH := [literal .rdi (x86TwistDelta+96-821),lea .rsi .r13 248 7]
def startKey := [lea .rcx .rbp 144 7,lea .rdx .r13 440 7]
def copyKey := (List.replicate 18 copyStep).flatten
def negZ := [lea .rdi .rbp 288 7,lea .rsi .rbp 1256 7]
def canonZ := canonY
def genQ := startTwist 1137 584 ++ copyTwist ++ startReal 1490 776 ++ copyOne ++ zeros 824
def mulQ := [lea .rdi .r13 584 7,lea .rsi .rbp 352 7,lea .rdx .rbp 1256 7]
def addQ := [lea .rdi .rbx 0 3,lea .rsi .rbp 1256 7,lea .rdx .r13 584 7]
def count : List Instr := [⟨.mov .q (.mem (fromReg .r13)) (.imm 2),8⟩]
def pairing := [move .rdi .r13,lea .rsi .rbp 1256 7,move .rdx .r12]
def release := returnCode 8#64 4
def call (site delta : Int) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (delta-site-5))),5⟩
def negDelta (adx : Bool) := if adx then x86ADXFp2NegDelta else x86Fp2NegDelta

def code (adx : Bool) :=
  enter ++
  capture ++
  negY ++ [call 44 x86NegDelta] ++
  canonY ++ [call 63 x86CanonicalDelta] ++
  genP ++
  mulP ++ [call 325 x86G1MulDelta] ++
  addP ++ [call 345 x86G1AddDelta] ++
  genH ++
  negH ++ [call 828 (negDelta adx)] ++
  startKey ++
  copyKey ++
  negZ ++ [call 1113 x86NegDelta] ++
  canonZ ++ [call 1132 x86CanonicalDelta] ++
  genQ ++
  mulQ ++ [call 1622 x86G2MulDelta] ++
  addQ ++ [call 1644 x86G2AddDelta] ++
  count ++
  pairing ++ [call 1670 x86PairingDelta] ++
  release

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code

end Crypto.Kzg.VerifyImpl.X86_64
