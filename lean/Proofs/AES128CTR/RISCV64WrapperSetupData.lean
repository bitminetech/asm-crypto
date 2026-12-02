import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64WrapperIO

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)

private theorem header_operands :
    wrapperHeaderCode.filterMap Op.memoryOperand = [⟨true, 20#5, 8#64, .double⟩, ⟨true, 20#5, 16#64, .double⟩] := by
  decide +kernel

private theorem argument_operands :
    (wrapperXorArguments ++ [wrapperXorCall]).filterMap Op.memoryOperand = [⟨false, 19#5, 8#64, .double⟩] := by
  decide +kernel

private theorem header_fixed : FixedOperands [19#5, 20#5] wrapperHeaderCode := FixedOperands.of_check (by decide +kernel)
private theorem arguments_fixed : FixedOperands [19#5] (wrapperXorArguments ++ [wrapperXorCall]) :=
  FixedOperands.of_check (by decide +kernel)

theorem wrapper_setup_data (s : CPU)
    (offset : (Access.read (s.reg 19#5 + 8#64) .double).permitted s.mem = true)
    (size : (Access.write (s.reg 20#5 + 8#64) .double).permitted s.mem = true)
    (count : (Access.write (s.reg 20#5 + 16#64) .double).permitted s.mem = true) :
    DataGrants (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) s := by
  rw [List.append_assoc, data_grants_append]
  refine ⟨DataGrants.of_fixed_operands _ s _ header_fixed ?_, DataGrants.of_fixed_operands _ _ _ arguments_fixed ?_⟩
  · intro op present operand identified
    have hit : operand ∈ wrapperHeaderCode.filterMap Op.memoryOperand := List.mem_filterMap.mpr ⟨op, present, identified⟩
    rw [header_operands] at hit
    rcases List.mem_cons.mp hit with rfl | next
    · exact size
    · obtain rfl := List.mem_singleton.mp next
      exact count
  · intro op present operand identified
    have hit : operand ∈ (wrapperXorArguments ++ [wrapperXorCall]).filterMap Op.memoryOperand :=
      List.mem_filterMap.mpr ⟨op, present, identified⟩
    rw [argument_operands] at hit
    obtain rfl := List.mem_singleton.mp hit
    have same : (runDecoded wrapperHeaderCode s).reg 19#5 = s.reg 19#5 := header_fixed.keeps s 19#5 (by decide)
    change (Access.read ((runDecoded wrapperHeaderCode s).reg 19#5 + 8#64) .double).permitted _ = true
    rw [same]
    exact run_permitted_after _ _ _ offset

end Crypto.AES128CTR.RISCV64
