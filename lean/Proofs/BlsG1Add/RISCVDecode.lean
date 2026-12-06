import Proofs.RISCV64.Generated.SailBlsG1AddDecode
import Proofs.RISCV64.Generated.SailBlsG1AddSelectDecode
import Proofs.ModularAdd.RISCVSail

set_option autoImplicit false

namespace Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile idx fits
  apply blsg1addDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg1addDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem selector_sail : CheckedSailImage riscvSelectInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile idx fits
  apply blsg1addselectDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsg1addselectDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsG1Add.RISCV64
