import LeanRV64D.DecodeExt
import LeanRV64D.Fetch
import Mathlib.Tactic.DSimpPercent

/-! Scalar RV64 integer execution on the pinned Sail sequential machine.
The instruction bodies, compressed expansion, decoder and fetch all come from Sail.
The caller observes a successful retirement or the absence of one. -/

noncomputable section

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

/-- Specialize Sail's instruction dispatcher at elaboration time. This keeps
unrelated platform services (for example softfloat) out of the scalar closure. -/
local macro "sailCase% " "[" l:Lean.Parser.Tactic.simpLemma "]" i:term : term =>
  `(some (dsimp% only [LeanRV64D.Functions.execute, $l] (LeanRV64D.Functions.execute $i)))

def executeScalar : instruction → Option (SailM ExecutionResult)
  | .Make_instruction_U (.UTYPE operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_U] (.Make_instruction_U (.UTYPE operands))
  | .Make_instruction_J (.JAL operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_J] (.Make_instruction_J (.JAL operands))
  | .Make_instruction_J (.JALR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_J] (.Make_instruction_J (.JALR operands))
  | .Make_instruction_B (.BTYPE operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_B] (.Make_instruction_B (.BTYPE operands))
  | .Make_instruction_I (.ITYPE operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_I] (.Make_instruction_I (.ITYPE operands))
  | .Make_instruction_S (.SHIFTIOP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_S] (.Make_instruction_S (.SHIFTIOP operands))
  | .Make_instruction_R (.RTYPE operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_R] (.Make_instruction_R (.RTYPE operands))
  | .Make_instruction_L (.LOAD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_L] (.Make_instruction_L (.LOAD operands))
  | .Make_instruction_S (.STORE operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_S] (.Make_instruction_S (.STORE operands))
  | .Make_instruction_A (.ADDIW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_A] (.Make_instruction_A (.ADDIW operands))
  | .Make_instruction_R (.RTYPEW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_R] (.Make_instruction_R (.RTYPEW operands))
  | .Make_instruction_S (.SHIFTIWOP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_S] (.Make_instruction_S (.SHIFTIWOP operands))
  | .Make_instruction_M (.MUL operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_M] (.Make_instruction_M (.MUL operands))
  | .Make_instruction_C (.C_NOP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_NOP operands))
  | .Make_instruction_C (.C_ADDI4SPN operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDI4SPN operands))
  | .Make_instruction_C (.C_LW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LW operands))
  | .Make_instruction_C (.C_LD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LD operands))
  | .Make_instruction_C (.C_SW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SW operands))
  | .Make_instruction_C (.C_SD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SD operands))
  | .Make_instruction_C (.C_ADDI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDI operands))
  | .Make_instruction_C (.C_ADDIW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDIW operands))
  | .Make_instruction_C (.C_LI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LI operands))
  | .Make_instruction_C (.C_ADDI16SP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDI16SP operands))
  | .Make_instruction_C (.C_LUI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LUI operands))
  | .Make_instruction_C (.C_SRLI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SRLI operands))
  | .Make_instruction_C (.C_SRAI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SRAI operands))
  | .Make_instruction_C (.C_ANDI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ANDI operands))
  | .Make_instruction_C (.C_SUB operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SUB operands))
  | .Make_instruction_C (.C_XOR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_XOR operands))
  | .Make_instruction_C (.C_OR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_OR operands))
  | .Make_instruction_C (.C_AND operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_AND operands))
  | .Make_instruction_C (.C_SUBW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SUBW operands))
  | .Make_instruction_C (.C_ADDW operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADDW operands))
  | .Make_instruction_C (.C_J operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_J operands))
  | .Make_instruction_C (.C_BEQZ operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_BEQZ operands))
  | .Make_instruction_C (.C_BNEZ operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_BNEZ operands))
  | .Make_instruction_C (.C_SLLI operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SLLI operands))
  | .Make_instruction_C (.C_LWSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LWSP operands))
  | .Make_instruction_C (.C_LDSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_LDSP operands))
  | .Make_instruction_C (.C_SWSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SWSP operands))
  | .Make_instruction_C (.C_SDSP operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_SDSP operands))
  | .Make_instruction_C (.C_JR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_JR operands))
  | .Make_instruction_C (.C_JALR operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_JALR operands))
  | .Make_instruction_C (.C_MV operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_MV operands))
  | .Make_instruction_C (.C_ADD operands) => sailCase% [LeanRV64D.Functions.execute_Make_instruction_C] (.Make_instruction_C (.C_ADD operands))
  | _ => none

def executeSupported (i : instruction) : SailM ExecutionResult :=
  (executeScalar i).getD (pure (.Illegal_Instruction ()))

/-- As in Sail's step, set the sequential next PC first, honor one compressed
instruction redirection, then commit the PC upon successful retirement. -/
def retireScalar (bytes : Nat) (i : instruction) : SailM Bool := do
  set_next_pc ((← get_arch_pc ()) + BitVec.ofNat 64 bytes)
  let result ← executeSupported i
  let result ← match result with
    | .ExecuteAs expanded => executeSupported expanded
    | other => pure other
  match result with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

/-- Fetch under Sail's translation, PMA, PMP and RAM rules. Decode on the
same machine as the fetch and the register and memory effects. -/
def stepScalar : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC bits =>
    if !(← currentlyEnabled .Ext_Zca) then return none
    let i ← ext_decode_compressed bits
    return if ← retireScalar 2 i then some i else none
  | .F_Base bits =>
    let i ← ext_decode bits
    return if ← retireScalar 4 i then some i else none
  | _ => return none

end Crypto.RISCV64.SailPort
