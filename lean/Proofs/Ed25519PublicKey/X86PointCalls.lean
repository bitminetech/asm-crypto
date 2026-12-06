import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Ed25519PublicKey.X86FieldImages
import Proofs.SHA512Block.X86SeedWrapperImages
import Proofs.X86_64.FieldReplay
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointCall PointOperation FieldOperation additionCalls doublingCalls)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedDecode)
open Crypto.X86_64.FieldReplay (decodeAt)

def pointImage : PointOperation → List (Array UInt8)
  | .addition => Ed25519PublicKeyImage.X86_64.point_add
  | .doubling => Ed25519PublicKeyImage.X86_64.point_double

def callOffsets : PointOperation → List Nat
  | .addition => [370, 399, 428, 450, 479, 508, 534, 562, 588, 617, 646, 675, 704, 733, 757, 782, 807, 832]
  | .doubling => [178, 201, 224, 253, 282, 304, 333, 362, 391, 420, 444, 469, 494, 519]

def fieldTarget : PointOperation → FieldOperation → Nat
  | .addition, .add => 3616
  | .addition, .sub => 3696
  | .addition, .mul => 3072
  | .doubling, .add => 2752
  | .doubling, .sub => 2832
  | .doubling, .mul => 2208

def prepareAddress (p : DataArg) (destination : GPR) : Instr :=
  match p with
  | .stack off => ⟨.lea .q destination {base := some .rsp, disp := BitVec.ofNat 64 off},
      if off = 0 then 4 else if off < 128 then 5 else 8⟩
  | .result 0 => ⟨.mov .q (.reg destination) (.reg .rbx), 3⟩
  | .result off => ⟨.lea .q destination {base := some .rbx, disp := BitVec.ofNat 64 off}, 4⟩

def pointArgs (call : PointCall) : List Instr :=
  [prepareAddress call.destination .rdi, prepareAddress call.left .rsi,
    match call.right with
    | .data arg => prepareAddress arg .rdx
    | .twiceCoefficient => ⟨.lea .q .rdx {ripRel := true, disp := 0xcce#64}, 7⟩]

def fieldBranch (op : PointOperation) (offset : Nat) (call : PointCall) : Instr :=
  ⟨.call (.rel (BitVec.ofNat 64 (fieldTarget op call.operation) - BitVec.ofNat 64 (offset + 5))), 5⟩

private def decodedAtChain (op : PointOperation) : Nat → List Instr → Bool
  | _, [] => true
  | pc, i :: tail => (decodeAt seedDecode (pointImage op) pc == some i) &&
      decodedAtChain op (pc + i.len) tail

private def pointCallChecked (op : PointOperation) (pair : Nat × PointCall) : Bool :=
  let args := pointArgs pair.2
  decodedAtChain op (pair.1 - (args.map Instr.len).sum) args &&
  (decodeAt seedDecode (pointImage op) pair.1 == some (fieldBranch op pair.1 pair.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem pointCalls_decode :
    ((callOffsets .addition).zip additionCalls).all (pointCallChecked .addition) = true ∧
    ((callOffsets .doubling).zip doublingCalls).all (pointCallChecked .doubling) = true := by decide +kernel

end Crypto.Ed25519.PublicKey.X86_64
