import Proofs.RISCV64.Generated.SailKzgDomainDecode
import Proofs.KzgRootsOfUnity.RISCVSail

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.RootsOfUnity.RISCV64 (Op valid)

theorem wrapper_valid : (riscvInstructions.all fun chunk => (decodeChunk chunk).any valid) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (inside : idx < riscvInstructions.length) :
    ChunkImageDecodeAt projection decodeChunk riscvInstructions machine idx := by
  apply kzgDomainDecode machine profile idx
  rw [show kzgDomainStarts = List.range riscvInstructions.length by decide +kernel]
  exact List.mem_range.mpr inside

theorem operands_retire {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : Op}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : valid op = true) (mem : OperandMemory s (op.accesses s))
    (projected : projection (op.width, ast) = some op) : RetiresTo m op.width ast (op.step s) := by
  unfold projection at projected
  split at projected
  · obtain rfl := Option.some.inj projected
    have shape := congrArg Prod.snd (show (sizeArg.width, ast) =
      (2, LeanRV64D.instruction.C_LUI (1#6, .Regidx 11#5)) from by assumption)
    change ast = .C_LUI (1#6, .Regidx 11#5) at shape
    subst ast
    exact hmac_c_lui_retires_at_width m s view 11#5 1#6 2
  · exact Crypto.Kzg.RootsOfUnity.RISCV64.operands_retire board view even legal mem projected

end Crypto.Kzg.Domain.RISCV64
