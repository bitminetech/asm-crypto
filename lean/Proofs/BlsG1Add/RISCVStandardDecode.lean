import Proofs.RISCV64.Generated.SailBlsG1AddStandardDecode
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage StandardImage.riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile idx fits
  apply blsg1addstandardDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg1addstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsG1Add.Standard.RISCV64
