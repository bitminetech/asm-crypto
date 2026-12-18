import Proofs.BlsMillerAdd.X86Prepare

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.BlsMillerAdd.Image
open Crypto.ChaCha20.X86_64 (fromReg relative)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Keccak256 (instructionAt)

def operations (adx : Bool) : List Instr :=
  lineSites.flatMap fun (s, site) => arguments s ++ [call adx s site]

def copyQ : List Instr :=
  [move .rsi .r12, move .rdi .r14, ⟨.mov .d (.reg .rcx) (.imm 24), 5⟩]

def copyCycle : List Instr :=
  [loadWord .rax .rsi 0 3, saveWord .rdi 0 .rax 3, ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩, ⟨.un .dec .d (.reg .rcx), 2⟩, ⟨.jcc .ne (-18#64), 2⟩]

def oneOffset (adx : Bool) := if adx then x86ADXOneDelta else x86OneDelta

def fillZ (adx : Bool) : List Instr :=
  [⟨.lea .q .rcx (relative (BitVec.ofInt 64 (oneOffset adx - 333))), 7⟩, ptr .rdx .r14 192] ++
  ((List.range 6).map fun i =>
    [loadWord .rax .rcx (BitVec.ofNat 64 (8 * i)) (if i = 0 then 3 else 4),
     saveWord .rdx (BitVec.ofNat 64 (8 * i)) .rax (if i = 0 then 3 else 4)]).flatten ++
  [ptr .rcx .r14 240, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
  (List.replicate 6 [saveWord .rcx 0 .rax 3, ptr .rcx .rcx 8]).flatten

def copyT : List Instr :=
  [move .rsi .rbp, ptr .rdi .r14 288, ⟨.mov .d (.reg .rcx) (.imm 36), 5⟩]

def sumArgs : List Instr := [ptr .rdi .r14 288, ptr .rsi .r14 0, ptr .rdx .rbp 0]
def sumDelta (adx : Bool) := if adx then x86ADXG2AddDelta else x86G2AddDelta
def sumCall (adx : Bool) : Instr := ⟨.call (.rel (BitVec.ofInt 64 (sumDelta adx - 489))), 5⟩
def release : List Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 680#64 7

def code (adx : Bool) := capture ++ operations adx ++ copyQ ++ copyCycle ++ fillZ adx ++ copyT ++
  copyCycle ++ sumArgs ++ [sumCall adx] ++ release

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

theorem sum_decoded (adx : Bool) : instructionAt (decoded adx) 484 = some (sumCall adx) := by
  cases adx <;> decide +kernel

#print axioms exact_code
#print axioms sum_decoded

end Crypto.BlsMillerAdd.X86_64
