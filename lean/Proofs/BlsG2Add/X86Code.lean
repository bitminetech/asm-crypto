import Proofs.BlsG2Double.X86Code
import Proofs.BlsG2Add.Plan
import Models.BlsG2AddImage

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG2Add.X86_64

open X86
open Crypto.BlsG2Double (Callee)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.KzgBitReversal.X86_64 (move)

abbrev FeatureProfile := Crypto.BlsG2Double.X86_64.FeatureProfile
abbrev hasADX [Crypto.BlsG2Double.X86_64.FeatureProfile] := Crypto.BlsG2Double.X86_64.hasADX
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

def selectedInstructions := if hasADX then x86ADXInstructions else x86Instructions

def capture : List Instr :=
  callerEnter 1064#64 7 ++ [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx]

def address (reg : GPR) : Operand → Instr
  | .first i =>
    ⟨.lea .q reg (fromReg .rbx (BitVec.ofNat 64 (96*i.val))), if i.val = 0 then 3 else if i.val = 1 then 4 else 7⟩
  | .second i =>
    ⟨.lea .q reg (fromReg .rbp (BitVec.ofNat 64 (96*i.val))), if i.val < 2 then 4 else 7⟩
  | .temporary i =>
    let off := 96*i.val
    ⟨.lea .q reg (fromReg .rsp (BitVec.ofNat 64 off)), if off = 0 then 4 else if off < 128 then 5 else 8⟩

def arguments (stage : Stage) : List Instr :=
  [address .rdi stage.left] ++
    if stage.callee = .square then [address .rsi (.temporary stage.output)]
    else [address .rsi stage.right, address .rdx (.temporary stage.output)]

def delta : Callee → Int
  | .add => if hasADX then x86ADXAddDelta else x86AddDelta
  | .sub => if hasADX then x86ADXSubDelta else x86SubDelta
  | .square => x86SquareDelta
  | .mul => x86MulDelta

def linkedCall (target : Int) (offset : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (target - offset - 5))), 5⟩

def sites : List (Stage × Nat) := List.zip (projections ++ generic) x86Calls

def matched (bytes : List (Array UInt8)) (offset : Nat) (code : List Instr) : Bool :=
  match code with
  | [] => true
  | first :: rest =>
    match bytes with
    | [] => false
    | head :: tail =>
      if offset = 0 then
        (Crypto.BlsG2Double.X86_64.decodeChunk head == some first) && matched tail 0 rest
      else if head.size ≤ offset then matched tail (offset-head.size) code
      else false
termination_by bytes.length

theorem stage_sites : sites.all
    (fun (stage, offset) =>
      matched selectedInstructions (offset - ((arguments stage).map Instr.len).sum)
        (arguments stage ++ [linkedCall (delta stage.callee) offset])) = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem entry_and_double :
    matched selectedInstructions 0 capture = true ∧
    matched selectedInstructions 1248
      [address .rdi (.first 0),address .rsi (.temporary 0),linkedCall x86DoubleDelta 1255] = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

end Crypto.BlsG2Add.X86_64
