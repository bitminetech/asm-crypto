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
local macro "sailCase% " i:term : term =>
  `(some (dsimp% only [LeanRV64D.Functions.execute] (LeanRV64D.Functions.execute $i)))

def executeScalar : instruction → Option (SailM ExecutionResult)
  | .UTYPE operands => sailCase% (.UTYPE operands)
  | .JAL operands => sailCase% (.JAL operands)
  | .JALR operands => sailCase% (.JALR operands)
  | .BTYPE operands => sailCase% (.BTYPE operands)
  | .ITYPE operands => sailCase% (.ITYPE operands)
  | .SHIFTIOP operands => sailCase% (.SHIFTIOP operands)
  | .RTYPE operands => sailCase% (.RTYPE operands)
  | .LOAD operands => sailCase% (.LOAD operands)
  | .STORE operands => sailCase% (.STORE operands)
  | .ADDIW operands => sailCase% (.ADDIW operands)
  | .RTYPEW operands => sailCase% (.RTYPEW operands)
  | .SHIFTIWOP operands => sailCase% (.SHIFTIWOP operands)
  | .MUL operands => sailCase% (.MUL operands)
  | .C_NOP operands => sailCase% (.C_NOP operands)
  | .C_ADDI4SPN operands => sailCase% (.C_ADDI4SPN operands)
  | .C_LW operands => sailCase% (.C_LW operands)
  | .C_LD operands => sailCase% (.C_LD operands)
  | .C_SW operands => sailCase% (.C_SW operands)
  | .C_SD operands => sailCase% (.C_SD operands)
  | .C_ADDI operands => sailCase% (.C_ADDI operands)
  | .C_ADDIW operands => sailCase% (.C_ADDIW operands)
  | .C_LI operands => sailCase% (.C_LI operands)
  | .C_ADDI16SP operands => sailCase% (.C_ADDI16SP operands)
  | .C_LUI operands => sailCase% (.C_LUI operands)
  | .C_SRLI operands => sailCase% (.C_SRLI operands)
  | .C_SRAI operands => sailCase% (.C_SRAI operands)
  | .C_ANDI operands => sailCase% (.C_ANDI operands)
  | .C_SUB operands => sailCase% (.C_SUB operands)
  | .C_XOR operands => sailCase% (.C_XOR operands)
  | .C_OR operands => sailCase% (.C_OR operands)
  | .C_AND operands => sailCase% (.C_AND operands)
  | .C_SUBW operands => sailCase% (.C_SUBW operands)
  | .C_ADDW operands => sailCase% (.C_ADDW operands)
  | .C_J operands => sailCase% (.C_J operands)
  | .C_BEQZ operands => sailCase% (.C_BEQZ operands)
  | .C_BNEZ operands => sailCase% (.C_BNEZ operands)
  | .C_SLLI operands => sailCase% (.C_SLLI operands)
  | .C_LWSP operands => sailCase% (.C_LWSP operands)
  | .C_LDSP operands => sailCase% (.C_LDSP operands)
  | .C_SWSP operands => sailCase% (.C_SWSP operands)
  | .C_SDSP operands => sailCase% (.C_SDSP operands)
  | .C_JR operands => sailCase% (.C_JR operands)
  | .C_JALR operands => sailCase% (.C_JALR operands)
  | .C_MV operands => sailCase% (.C_MV operands)
  | .C_ADD operands => sailCase% (.C_ADD operands)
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
