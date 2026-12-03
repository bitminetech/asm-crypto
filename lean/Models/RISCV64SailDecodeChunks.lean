import Models.RISCV64SailDecodeHMAC

namespace Crypto.RISCV64.SailPort

open LeanRV64D

/-- At a linked instruction chunk, Sail produces the original AST without
changing machine state, and the legacy decoder agrees on the projected operation. -/
def ChunkImageDecodeAt {α : Type}
    (project : Nat × instruction → Option α) (legacyDecode : Array UInt8 → Option α)
    (chunks : List (Array UInt8)) (s : RegisterMachine) (idx : Nat) : Prop :=
  let chunk := chunks[idx]!
  ∃ (width : Nat) (ast : instruction) (legacy : α),
    decodeResult s (fun off => chunk[off]!.toBitVec) 0 chunk.size =
      some (width, .ok ast s) ∧
    project (width, ast) = some legacy ∧ legacyDecode chunk = some legacy

end Crypto.RISCV64.SailPort
