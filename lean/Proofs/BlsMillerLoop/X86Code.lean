import Proofs.BlsMillerLoop.X86Image
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.Poly1305.X86_64 (callerEnter loadWord saveWord)
open Crypto.KzgBitReversal.X86_64 (move immediate)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord clear shiftExponent lowBit)
open Crypto.ChaCha20.X86_64 (fromReg)

def beginPass : List Instr := [move .r15 .rbp,saveWord .rsp 0 .r12 4]
def capture : List Instr := callerEnter 8#64 4 ++
  [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx] ++ beginPass

def copyWord : List Instr := [loadWord .rax .rcx 0 3, saveWord .rdx 0 .rax 3,
  ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩, ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩]

def one (site : Int) (dst : GPR) (off : Nat) (zeros : Nat) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta-site-7)},7⟩,
   ⟨.lea .q .rdx (fromReg dst (BitVec.ofNat 64 off)),if off = 0 then 3 else 7⟩] ++
  ((List.range 6).map copyOneWord).flatten ++
  [⟨.lea .q .rcx (fromReg dst (BitVec.ofNat 64 (off+48))),if off = 0 then 4 else 7⟩,clear] ++
  (List.replicate zeros [saveWord .rcx 0 .rax 3,⟨.lea .q .rcx (fromReg .rcx 8),4⟩]).flatten

def bump : List Instr := [⟨.bin .add .q (.reg .r15) (.imm 576#64),7⟩,
  ⟨.bin .sub .q (.mem {base := some .rsp}) (.imm 1#64),5⟩]

def seed : List Instr :=
  [⟨.lea .q .rcx (fromReg .r15 0),3⟩,⟨.lea .q .rdx (fromReg .r15 288),7⟩] ++
  (List.replicate 24 copyWord).flatten ++ one 379 .r15 480 6 ++ bump ++ [⟨.jcc .ne (-475#64),6⟩]

def initAcc : List Instr := one 508 .rbx 0 66 ++ [⟨.mov .d (.reg .r14) (.imm 62#64),6⟩]
def call (site delta : Int) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (delta-site-5))),5⟩
def squareArgs : List Instr := [⟨.lea .q .rdi (fromReg .rbx 0),3⟩,⟨.lea .q .rsi (fromReg .r13 0),4⟩]
def mulArgs := squareArgs ++ [⟨.lea .q .rdx (fromReg .r13 288),7⟩]
def stepArgs (add : Bool) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 288),7⟩] ++
  if add then [move .rsi .r15,⟨.lea .q .rdx (fromReg .r15 192),7⟩,move .rcx .r13]
  else [⟨.lea .q .rsi (fromReg .r15 192),7⟩,move .rdx .r13]

def copyBody (sq : Bool) : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem {base := some .r13,index := some .rax,disp := if sq then 0 else 288}),
    if sq then 5 else 8⟩,
   ⟨.mov .q (.mem {base := some .rbx,index := some .rax}) (.reg .rcx),4⟩,
   immediate .add .rax 8#64,⟨.bin .cmp .q (.reg .rax) (.imm 576#64),6⟩]

def copy (sq : Bool) := [clear] ++ copyBody sq ++ [⟨.jcc .ne (if sq then -21#64 else -24#64),2⟩]

def exptest : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {ripRel := true,disp := BitVec.ofInt 64 (x86XDelta-1174)}),7⟩,
   ⟨.mov .d (.reg .rcx) (.reg .r14),3⟩,shiftExponent,lowBit,⟨.jcc .e 91#64,2⟩]

def sweep (add : Bool) := beginPass ++ stepArgs add ++
  [if add then call 1211 x86AddDelta else call 1103 x86DoubleDelta] ++
  mulArgs ++ [call (if add then 1230 else 1122) x86MulLineDelta] ++ copy false ++ bump ++
  [⟨.jcc .ne (if add then -84#64 else -81#64),2⟩]

def squareBlock : List Instr := [immediate .cmp .r14 62#64,⟨.jcc .e 35#64,2⟩] ++
  squareArgs ++ [call 1051 x86SquareDelta] ++ copy true

def latch : List Instr := [immediate .sub .r14 1#64,⟨.jcc .ns (-247#64),6⟩]
def release := returnCode 8#64 4
def code := capture ++ seed ++ initAcc ++ squareBlock ++ sweep false ++ exptest ++ sweep true ++ latch ++ release

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

theorem adx_bytes : x86ADXInstructions = x86Instructions ∧ x86ADXOneDelta = x86OneDelta ∧
    x86ADXXDelta = x86XDelta ∧ x86ADXSquareDelta = x86SquareDelta ∧ x86ADXDoubleDelta = x86DoubleDelta ∧
    x86ADXAddDelta = x86AddDelta ∧ x86ADXMulLineDelta = x86MulLineDelta := by decide +kernel

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some code := by
  have base : x86Instructions.mapM decodeChunk = some code := by decide +kernel
  cases adx
  · exact base
  · rw [bytes,if_pos rfl,adx_bytes.1];exact base

#print axioms adx_bytes
#print axioms exact_code

end Crypto.BlsMillerLoop.X86_64
