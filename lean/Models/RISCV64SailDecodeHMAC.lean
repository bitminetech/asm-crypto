import Models.RISCV64SailDecodeProof
import Proofs.HMACSHA256.RISCV64Code

namespace Crypto.RISCV64.SailPort

open LeanRV64D

/-- Project Sail operands onto the vocabulary shared by the linked HMAC and
HKDF proofs. Their compressed LUI encoding is expressed as an immediate move. -/
def hmacInstruction (decoded : Nat × instruction) : Option Crypto.HMACSHA256.RISCV64.Op := do
  let (width, ast) := decoded
  match ast with
  | .RTYPE (r, l, d, .SUB) => return .sub (index d) (index l) (index r)
  | .UTYPE (imm, d, .LUI) => return .lui (index d) ((imm ++ 0#12).signExtend 64)
  | .JAL (imm, d) => return .jal (index d) (imm.signExtend 64)
  | .C_SUB (d, r) =>
    let dst := index (Functions.creg2reg_idx d)
    let rhs := index (Functions.creg2reg_idx r)
    return .sub dst dst rhs true
  | .C_LUI _ =>
    match expanded ast with
    | some (.ExecuteAs (.UTYPE (imm, d, .LUI))) =>
      return .scalar ⟨.addi (index d) 0 ((imm ++ 0#12).signExtend 64), width⟩
    | _ => none
  | _ => return .scalar (← shaInstruction decoded)

def HMACImageDecodeAt (routine : Crypto.HMACSHA256.Routine)
    (s : RegisterMachine) (off : Nat) : Prop :=
  ∃ (bytes : Nat) (ast : instruction) (legacy : Crypto.HMACSHA256.RISCV64.Op),
    decodeResult s (fun idx => routine.image[idx]!.toBitVec) off routine.image.size =
      some (bytes, .ok ast s) ∧
    hmacInstruction (bytes, ast) = some legacy ∧
    Crypto.HMACSHA256.RISCV64.decodeAtBound routine off routine.image.size = some legacy

end Crypto.RISCV64.SailPort
