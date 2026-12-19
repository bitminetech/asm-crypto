import Proofs.BlsPairingCheck.X86Image
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.BlsPairingCheck.Image
open X86
open Crypto.Poly1305.X86_64 (callerEnter loadWord saveWord)
open Crypto.KzgBitReversal.X86_64 (move immediate)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord clear shiftExponent lowBit)
open Crypto.ChaCha20.X86_64 (fromReg)

def clearCount : Instr := ⟨.bin .xor .d (.reg .r15) (.reg .r15),3⟩
def test (r : GPR) : Instr := ⟨.bin .test .q (.reg r) (.reg r),3⟩
def capture : List Instr := callerEnter 8#64 4 ++
  [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,loadWord .r13 .rbx 0 3,
   ⟨.lea .q .r14 (fromReg .rbx 8),4⟩,clearCount]

def initAcc : List Instr :=
  [⟨.lea .q .rcx {ripRel := true,disp := BitVec.ofInt 64 (x86OneDelta-40)},7⟩,
   ⟨.lea .q .rdx (fromReg .rbp),4⟩] ++ ((List.range 6).map copyOneWord).flatten ++
  [⟨.lea .q .rcx (fromReg .rbp 48),4⟩,clear] ++
  (List.replicate 66 [saveWord .rcx 0 .rax 3,⟨.lea .q .rcx (fromReg .rcx 8),4⟩]).flatten

def testWord : List Instr :=
  [⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)),3⟩,⟨.lea .q .rcx (fromReg .rcx 8),4⟩]

def zero (r : GPR) (off : Val) (len n : Nat) : List Instr :=
  [⟨.lea .q .rcx (fromReg r off),len⟩,clear] ++ (List.replicate n testWord).flatten ++ [test .rax]

def call (site delta : Int) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (delta-site-5))),5⟩
def g2Args : List Instr :=
  [⟨.imulr .q .rbx (.reg .r15) (some 576),7⟩,
   ⟨.lea .q .rbx {base := some .rbp,index := some .rbx,disp := 1152},8⟩,
   ⟨.lea .q .rdi (fromReg .r14 144),7⟩,⟨.lea .q .rsi (fromReg .rbx),3⟩]
def g1Args : List Instr := [⟨.lea .q .rdi (fromReg .r14),3⟩,⟨.lea .q .rsi (fromReg .rbx 192),7⟩]
def advance := [immediate .add .r15 1#64]
def bump : List Instr := [⟨.bin .add .q (.reg .r14) (.imm 432),7⟩,immediate .sub .r13 1#64]
def full := [immediate .cmp .r15 4#64]
def conjArgs : List Instr := [⟨.lea .q .rdi (fromReg .rbp 576),7⟩,⟨.lea .q .rsi (fromReg .rbp 1152),7⟩]
def millerArgs := conjArgs ++ [move .rdx .r15,⟨.lea .q .rcx (fromReg .rbp 3456),7⟩]
def mulArgs : List Instr := [⟨.lea .q .rdi (fromReg .rbp),4⟩,⟨.lea .q .rsi (fromReg .rbp 1152),7⟩,
  ⟨.lea .q .rdx (fromReg .rbp 576),7⟩]
def copyBody : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem {base := some .rbp,index := some .rax,disp := 576}),8⟩,
   ⟨.mov .q (.mem {base := some .rbp,index := some .rax}) (.reg .rcx),5⟩,
   ⟨.lea .q .rax (fromReg .rax 8),4⟩,⟨.bin .cmp .q (.reg .rax) (.imm 576),6⟩]
def finalArgs : List Instr := [⟨.mov .q (.mem (fromReg .rbp 1152)) (.imm 2888),11⟩] ++ mulArgs

def compareWord : List Instr :=
  [loadWord .r8 .rcx 0 3,⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx)),3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩,⟨.lea .q .rcx (fromReg .rcx 8),4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8),4⟩]
def compareOne : List Instr :=
  [⟨.lea .q .r9 {ripRel := true,disp := BitVec.ofInt 64 (x86OneDelta-950)},7⟩,
   ⟨.lea .q .rcx (fromReg .rbp 576),7⟩,⟨.lea .q .rdx (fromReg .r9),3⟩,clear] ++
  (List.replicate 6 compareWord).flatten ++ [test .rax]
def publish : List Instr :=
  [⟨.setcc .e (.reg .rax),3⟩,⟨.movx .zero .d .b .rax (.reg .rax),3⟩,saveWord .r12 0 .rax 4]
def release := returnCode 8#64 4

def conjDelta (adx : Bool) := if adx then x86ADXConjugateDelta else x86ConjugateDelta
def code (adx : Bool) := capture ++ initAcc ++ [test .r13,⟨.jcc .e 342,6⟩] ++
  zero .r14 96 4 6 ++ [⟨.jcc .e 147,6⟩] ++ zero .r14 336 7 12 ++ [⟨.jcc .e 49,2⟩] ++
  g2Args ++ [call 747 x86G2AffineDelta] ++ g1Args ++ [call 762 x86G1AffineDelta] ++
  advance ++ bump ++ [⟨.jcc .e 10,2⟩] ++ full ++ [⟨.jcc .ne (-227#64),6⟩,test .r15,⟨.jcc .e 110,2⟩] ++
  millerArgs ++ [call 823 x86MillerDelta] ++ conjArgs ++ [call 842 (conjDelta adx)] ++
  mulArgs ++ [call 865 x86MultiplyDelta,clear] ++ copyBody ++
  [⟨.jcc .ne (-25#64),2⟩,clearCount,test .r13,⟨.jcc .ne (-342#64),6⟩] ++
  finalArgs ++ [call 938 x86FinalDelta] ++ compareOne ++ [⟨.jcc .ne 474,6⟩] ++
  zero .rbp 624 7 66 ++ publish ++ release

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code

end Crypto.BlsPairingCheck.X86_64
