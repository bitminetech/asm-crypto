import Models.BlsFpFromBytes64Image
import Proofs.X25519Add.Decode
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)
open Crypto.Poly1305.X86_64 (move loadWord saveWord)

def capture : List Instr :=
  saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩, move .rbx .rsi]

def loadLimb (index : Nat) : List Instr :=
  let source := 56 - 8 * index
  [loadWord .rax .rdi (BitVec.ofNat 64 source) (if source = 0 then 3 else 4),
   ⟨.bswap .q .rax, 3⟩,
   saveWord .rsp (BitVec.ofNat 64 (8 * index)) .rax (if index = 0 then 4 else 5)]

def zeroSlot : List Instr :=
  [saveWord .rcx 0 .rax 3, ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩]

def clearUpper : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp 64), 5⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
    zeroSlot ++ zeroSlot ++ zeroSlot ++ zeroSlot

def loadInput : List Instr := (List.range 8).flatMap loadLimb ++ clearUpper

def poolPointer (delta : Int) (next : Nat) : Instr :=
  ⟨.lea .q .rsi { ripRel := true, disp := BitVec.ofInt 64 (delta - next) }, 7⟩

def lowArguments : List Instr :=
  [⟨.lea .q .rdx (fromReg .rsp 96), 5⟩, ⟨.lea .q .rdi (fromReg .rsp), 4⟩,
   poolPointer x86RadixSquaredDelta 165]

def highArguments : List Instr :=
  [⟨.lea .q .rdx (fromReg .rsp), 4⟩, ⟨.lea .q .rdi (fromReg .rsp 48), 5⟩,
   poolPointer x86RadixCubedDelta 186]

def addArguments : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp 96), 5⟩,
   ⟨.lea .q .rsi (fromReg .rsp), 4⟩, ⟨.lea .q .rdx (fromReg .rbx), 3⟩]

def callAt (delta : Int) (site : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta - (site + 5)))), 5⟩

def code : List Instr :=
  capture ++ loadInput ++ lowArguments ++ [callAt x86MulDelta 165] ++
    highArguments ++ [callAt x86MulDelta 186] ++ addArguments ++ [callAt x86AddDelta 203] ++
    returnCode 152 7

theorem exact_code :
    x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some code := by decide +kernel

theorem same_adx_wrapper : x86ADXInstructions = x86Instructions := by decide +kernel

end Crypto.BlsFpFromBytes64.X86_64
