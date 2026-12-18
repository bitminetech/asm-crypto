import Proofs.BlsMillerAdd.X86Image
import Proofs.BlsMillerAdd.Plan
import Proofs.BlsMiller.Run
import Proofs.ModularAdd.X86Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

namespace Crypto.BlsMillerAdd.X86_64
open Crypto.BlsMillerAdd.Image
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
  | .work => .r14

def address (d : GPR) (k : Slot) : Instr :=
  ptr d (bankReg k.bank) (96 * k.index)

def arguments (stage : Stage) : List Instr :=
  [address .rdi stage.left] ++
  match stage.op with
  | .square | .neg => [address .rsi stage.out]
  | .scaleX => [ptr .rsi .r13 0, address .rdx stage.out]
  | .scaleY => [ptr .rsi .r13 48, address .rdx stage.out]
  | _ => [address .rsi stage.right, address .rdx stage.out]

def delta (adx : Bool) : BlsMiller.Op → Int
  | .add => 0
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
    s.fresh && decide (s.op ≠ .add) && (off + ((arguments s).map Instr.len).sum == site) &&
    checkArgs adx off (arguments s) && decide (site + 5 ≤ byteLength (bytes adx)) &&
    decide (instructionAt (decoded adx) site = some (call adx s site)), fun site => site + 5⟩

def lineSites : List (Stage × Nat) := List.zip stages x86Calls

theorem line_plan_exact : lineSites.map Prod.fst = stages := rfl

theorem line_sites (adx : Bool) :
    (schedule adx).valid lineSites 32 297 = true := by
  cases adx <;> decide +kernel

#print axioms line_plan_exact
#print axioms line_sites

end Crypto.BlsMillerAdd.X86_64
