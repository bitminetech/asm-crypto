import Proofs.ModularAdd.X86Replay
import Models.BlsG2DoubleImage
import Proofs.BlsG2Double.Plan
import Proofs.AES128CTR.X86Linked
import Proofs.KzgBitReversal.X86Code

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Double.X86_64

open X86
open Crypto.BlsG1Double (Stage stages)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.X86_64 (ByteReader byte fields)

def capture : List Instr := callerEnter 968#64 7 ++ [move .rbx .rdi, move .rbp .rsi]

def address (reg : GPR) : Crypto.BlsG1Double.Operand → Instr
  | .input i => ⟨.lea .q reg (fromReg .rbp (BitVec.ofNat 64 (96 * i.val))), if i.val < 2 then 4 else 7⟩
  | .temporary i =>
    let off := 96 * i.val
    ⟨.lea .q reg (fromReg .rsp (BitVec.ofNat 64 off)),
      if off = 0 then 4 else if off < 128 then 5 else 8⟩

def arguments (stage : Stage) : List Instr :=
  [address .rdi (.temporary stage.output), address .rsi stage.left] ++
    if callee stage = .square then [] else [address .rdx stage.right]

def Callee.delta : Callee → Int
  | .add => x86AddDelta
  | .sub => x86SubDelta
  | .square => x86SquareDelta
  | .mul => x86MulDelta

def call (stage : Stage) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (Callee.delta (callee stage) - offset - 5))), 5⟩

def operations : List Instr :=
  (List.zipWith (fun stage offset => arguments stage ++ [call stage offset]) stages x86Calls).flatten

def testWord : List Instr :=
  [⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩]

def zeroTest : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp 192), 7⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
  (List.replicate 12 testWord).flatten ++ [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩]

def selectWord (i : Nat) : List Instr :=
  let off := 8 * i
  [loadWord .rax .rsp (BitVec.ofNat 64 (672 + off)) 8,
   loadWord .r9 .rbp (BitVec.ofNat 64 off) (if off < 128 then 4 else 7),
   ⟨.cmov .e .q .rax (.reg .r9), 4⟩,
   saveWord .rbx (BitVec.ofNat 64 off) .rax (if off = 0 then 3 else if off < 128 then 4 else 7)]

def select : List Instr := ((List.range 36).map selectWord).flatten
def release : List Instr := returnCode 968#64 7
def code : List Instr := capture ++ operations ++ zeroTest ++ select ++ release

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
    (x86Instructions.take code.length).mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG2Double.X86_64
