import Proofs.RISCV64.Generated.SailKzgComputeCellsAndKzgProofsDecode
import Proofs.KzgRootsOfUnity.Qualified.RISCVSail
import Proofs.KzgComputeCellsAndKzgProofs.RISCVCode

set_option autoImplicit false

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op valid projection decodeChunk)

theorem wrapper_valid : (riscvInstructions.all fun chunk => (decodeChunk chunk).any valid) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (inside : idx < riscvInstructions.length) :
    ChunkImageDecodeAt projection decodeChunk riscvInstructions machine idx := by
  apply kzgcomputecellsandkzgproofsDecodeAtStarts machine profile idx
  rw [← Option.some.inj kzgcomputecellsandkzgproofsDecodeStartsComplete]
  exact List.mem_range.mpr inside

theorem operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : projection (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) :=
  Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.operands_retire board view even legal mem projected

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
