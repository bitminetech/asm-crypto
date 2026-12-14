import Proofs.ModularAdd.X86Replay
import Models.BlsG2DoubleImage
import Proofs.BlsG2Double.Plan
import Proofs.AES128CTR.X86Linked
import Proofs.KzgBitReversal.X86Code

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Double.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.X86_64 (ByteReader byte fields)

class FeatureProfile where
  accelerated : Bool

abbrev hasADX [FeatureProfile] : Bool := FeatureProfile.accelerated

variable [FeatureProfile]

def selectedInstructions : List (Array UInt8) := if hasADX then x86ADXInstructions else x86Instructions

def selectedCalls : List Nat := if hasADX then x86ADXCalls else x86Calls

def capture : List Instr := callerEnter 488#64 7 ++ [move .rbx .rsi, move .rbp .rdi]

def address (reg : GPR) : Crypto.BlsG2Double.Operand → Instr
  | .input i => ⟨.lea .q reg (fromReg .rbp (BitVec.ofNat 64 (96 * i.val))), if i.val < 2 then 4 else 7⟩
  | .temporary i =>
    let off := 96 * i.val
    ⟨.lea .q reg (fromReg .rsp (BitVec.ofNat 64 off)),
      if off = 0 then 4 else if off < 128 then 5 else 8⟩

def arguments (stage : Stage) : List Instr :=
  [address .rdi stage.left] ++
    if callee stage = .square then [address .rsi (.temporary stage.output)]
    else [address .rsi stage.right, address .rdx (.temporary stage.output)]

def Callee.delta (accelerated : Bool := false) : Callee → Int
  | .add => if accelerated then x86ADXAddDelta else x86AddDelta
  | .sub => if accelerated then x86ADXSubDelta else x86SubDelta
  | .square => if accelerated then x86ADXSquareDelta else x86SquareDelta
  | .mul => if accelerated then x86ADXMulDelta else x86MulDelta

def call (stage : Stage) (offset : Nat) (accelerated : Bool := false) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (Callee.delta accelerated (callee stage) - offset - 5))), 5⟩

def operations (accelerated : Bool := false) : List Instr :=
  let sites := if accelerated then x86ADXCalls else x86Calls
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset accelerated]) stages sites).flatten

def testWord : List Instr :=
  [⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩]

def zeroTest : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp 192), 7⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
  (List.replicate 12 testWord).flatten ++ [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩]

def selectWord (i : Nat) : List Instr :=
  let off := 8 * i
  [loadWord .rax .rsp (BitVec.ofNat 64 (96 + off)) (if 96 + off < 128 then 5 else 8),
   loadWord .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7),
   ⟨.cmov .e .q .rax (.reg .r9), 4⟩,
   saveWord .rbx (BitVec.ofNat 64 off) .rax (if off = 0 then 3 else if off < 128 then 4 else 7)]

def select : List Instr := ((List.range 36).map selectWord).flatten
def release : List Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 488#64 7
def codeFor (accelerated : Bool) : List Instr :=
  capture ++ operations accelerated ++ zeroTest ++ select ++ release

def code : List Instr := codeFor hasADX

private def decodeSelect (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  match ← byte bytes with
  | 0x0b =>
    let form ← fields bytes (rex - 0x40)
    return .bin .or .q (.reg form.r) form.rm
  | 0x0f =>
    guard ((← byte bytes) = 0x44)
    let form ← fields bytes (rex - 0x40)
    match form.rm with
    | .reg r => return .cmov .e .q form.r (.reg r)
    | _ => failure
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.AES128CTR.X86_64.decodeChunk bytes).orElse fun _ => do
    let (op, len) ← (decodeSelect bytes).run 0
    return ⟨op, len⟩

theorem exact_code :
    (x86Instructions.take (codeFor false).length).mapM decodeChunk = some (codeFor false) := by
  decide +kernel

theorem exact_accelerated_code :
    (x86ADXInstructions.take (codeFor true).length).mapM decodeChunk = some (codeFor true) := by
  decide +kernel

end Crypto.BlsG2Double.X86_64
