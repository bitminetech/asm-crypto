import Proofs.BlsMillerDouble.X86Image
import Proofs.BlsMillerDouble.Plan
import Proofs.BlsMiller.Gate
import Proofs.ModularAdd.X86Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerDouble.X86_64
open Crypto.BlsMillerDouble.Image
open Crypto.BlsMiller

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.P256.ModAdd.X86_64 (operationChecked)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

def ptr (d src : GPR) (off : Nat) : Instr :=
  let sib := if src = .r12 then 1 else 0
  let disp := if off = 0 ∧ src ≠ .rbp ∧ src ≠ .r13 then 0 else if off < 128 then 1 else 4
  ⟨.lea .q d (fromReg src (BitVec.ofNat 64 off)), 3 + sib + disp⟩

def bankReg : Bank → GPR
  | .state => .rbp
  | .affine => .r12
  | .line => .rbx
  | .work => .r13

def address (d : GPR) (k : Slot) : Instr :=
  ptr d (bankReg k.bank) (96 * k.index)

def arguments (stage : Stage) : List Instr :=
  [address .rdi stage.left] ++
  match stage.op with
  | .square | .neg => [address .rsi stage.out]
  | .scaleX => [ptr .rsi .r12 0, address .rdx stage.out]
  | .scaleY => [ptr .rsi .r12 48, address .rdx stage.out]
  | _ => [address .rsi stage.right, address .rdx stage.out]

def delta (adx : Bool) : BlsMiller.Op → Int
  | .add => if adx then x86ADXAddDelta else x86AddDelta
  | .sub => if adx then x86ADXSubDelta else x86SubDelta
  | .square => if adx then x86ADXSquareDelta else x86SquareDelta
  | .mul => if adx then x86ADXMulDelta else x86MulDelta
  | .neg => if adx then x86ADXNegDelta else x86NegDelta
  | .scaleX | .scaleY => if adx then x86ADXScaleDelta else x86ScaleDelta

def call (adx : Bool) (s : Stage) (site : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta adx s.op - site - 5))), 5⟩

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

def decoded (adx : Bool) :=
  decodeSequence decodeChunk Instr.len (byteLength (bytes adx)) 0 (bytes adx)

def checkArgs (adx : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: rest =>
    decide (instructionAt (decoded adx) off = some i ∧ off + i.len ≤ byteLength (bytes adx)) &&
    operationChecked i.op && Crypto.X86_64.linear i && checkArgs adx (off + i.len) rest

def schedule (adx : Bool) : Schedule :=
  ⟨fun off s site =>
    s.allowed false && (off + ((arguments s).map Instr.len).sum == site) &&
    checkArgs adx off (arguments s) && decide (site + 5 ≤ byteLength (bytes adx)) &&
    decide (instructionAt (decoded adx) site = some (call adx s site)), fun site => site + 5⟩

def firstSites : List (Stage × Nat) := List.zip first x86Calls

theorem first_plan_exact : firstSites.map Prod.fst = first := rfl

theorem first_sites (adx : Bool) :
    (schedule adx).valid firstSites 29 343 = true := by
  cases adx <;> decide +kernel

def remainingSites : List (Stage × Nat) := List.zip remaining (x86Calls.drop 15)

theorem remaining_plan_exact : remainingSites.map Prod.fst = remaining := rfl

theorem remaining_sites (adx : Bool) :
    (schedule adx).valid remainingSites 445 781 = true := by
  cases adx <;> decide +kernel

#print axioms first_plan_exact
#print axioms first_sites
#print axioms remaining_plan_exact
#print axioms remaining_sites

end Crypto.BlsMillerDouble.X86_64
