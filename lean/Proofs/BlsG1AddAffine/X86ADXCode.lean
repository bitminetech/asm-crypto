import Models.BlsG1AddAffineImage
import Proofs.BlsG1AddAffine.Plan
import Proofs.BlsG1Double.X86Code
import Proofs.Keccak256.X86Code
import Proofs.BlsFp12Conjugate.X86Code

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.BlsG1Double (Operation)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter loadWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.BlsG1Double.X86_64.decodeChunk bytes).orElse (fun _ => Crypto.Keccak256.X86_64.decodeChunk bytes)

def decoded := decodeSequence decodeChunk Instr.len (byteLength x86ADXInstructions) 0 x86ADXInstructions
def decodeAt := instructionAt decoded

def capture : List Instr := callerEnter 632 7 ++ [move .rbx .rdx, move .rbp .rdi, move .r12 .rsi]

def address (reg : GPR) : Operand → Instr
  | .first i => ⟨.lea .q reg (fromReg .rbp (BitVec.ofNat 64 (48 * i.val))), 4⟩
  | .second i => ⟨.lea .q reg (fromReg .r12 (BitVec.ofNat 64 (48 * i.val))), if i.val = 0 then 4 else 5⟩
  | .temporary i =>
    let off := 48 * i.val
    ⟨.lea .q reg (fromReg .rsp (BitVec.ofNat 64 off)), if off = 0 then 4 else if off < 128 then 5 else 8⟩

def arguments (stage : Stage) : List Instr :=
  [address .rdi stage.left, address .rsi stage.right, address .rdx (.temporary stage.output)]

def delta : Operation → Int
  | .add => x86ADXAddDelta
  | .sub => x86ADXSubDelta
  | .mul => x86ADXMulDelta

def linkedCall (target : Int) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (target - offset - 5))), 5⟩

def call (stage : Stage) (offset : Nat) : Instr := linkedCall (delta stage.operation) offset

def projectionSites : List (Stage × Nat) := List.zip projectionStages (x86ADXCalls.take 4)
def genericSites : List (Stage × Nat) := List.zip genericStages (x86ADXCalls.drop 5)

def matchesAt : Nat → List Instr → Bool
  | _, [] => true
  | offset, inst :: rest => decide (decodeAt offset = some inst) && matchesAt (offset + inst.len) rest

def checkedSites : List (Stage × Nat) → Nat → Nat → Bool
  | [], start, end_ => start == end_
  | (stage, site) :: rest, start, end_ =>
    (site == start + ((arguments stage).map Instr.len).sum) &&
      matchesAt start (arguments stage ++ [call stage site]) && checkedSites rest (site + 5) end_

def notEqual (offset target width : Nat) : Instr :=
  ⟨.jcc .ne (BitVec.ofInt 64 ((target : Int) - offset - width)), width⟩

def jump (offset target : Nat) : Instr := ⟨.jmp (.rel (BitVec.ofInt 64 ((target : Int) - offset - 5))), 5⟩
def zeroResult : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def testResult : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def eqWord : List Instr :=
  [loadWord .r8 .rcx 0 3,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩,
   ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩]

def compareField (first work : Val) : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp first), 4⟩, ⟨.lea .q .rdx (fromReg .rsp work), 5⟩, zeroResult] ++
    (List.replicate 6 eqWord).flatten ++ [testResult]

theorem field_sites :
    checkedSites projectionSites 0x140 0x18f = true ∧ projectionSites.map Prod.fst = projectionStages ∧
    checkedSites genericSites 0x335 0x578 = true ∧ genericSites.map Prod.fst = genericStages := by
  decide +kernel

theorem local_sites :
    matchesAt 0 capture = true ∧
    matchesAt 0x1a (Crypto.BlsG1Double.X86_64.zeroTest ++ [notEqual 0x4d 0x140 6]) = true ∧
    matchesAt 0x13b [jump 0x13b 0x67f] = true ∧
    matchesAt 0x18f (compareField 0 48 ++ [notEqual 0x203 0x335 6]) = true ∧
    matchesAt 0x209 (compareField 48 96 ++ [notEqual 0x27d 0x28f 2]) = true ∧
    matchesAt 0x27f [move .rdi .rbp, move .rsi .rbx, linkedCall x86ADXDoubleDelta 0x285, jump 0x28a 0x67f] = true ∧
    matchesAt 0x330 [jump 0x330 0x67f] = true ∧
    matchesAt 0x67f (zeroResult :: returnCode 632 7) = true := by decide +kernel

end Crypto.BlsG1AddAffine.X86_64.ADX
