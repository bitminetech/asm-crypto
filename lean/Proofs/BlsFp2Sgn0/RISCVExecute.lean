import Proofs.AES128CTR.RISCV64Code

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op)

def execute (code : List Op) (s : CPU) := code.foldl (fun a i => i.step a) s

theorem lift_execute (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = Crypto.Poly1305.RISCV64.execute ops s := by
  unfold execute Crypto.Poly1305.RISCV64.execute
  rw [List.foldl_map]
  rfl

theorem execute_append (first rest : List Op) (s : CPU) :
    execute (first ++ rest) s = execute rest (execute first s) := List.foldl_append

end Crypto.BlsFp2Sgn0.RISCV64
