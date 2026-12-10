import Proofs.BlsG1Add.RISCVSelectCode
import Proofs.BlsG1Add.RISCVStandardStart

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands DataOperand observations run_core data_grants_append)
open Crypto.Poly1305.RISCV64 (execute)

structure WordGrants (s : CPU) : Prop where
  general : (Access.read (s.reg 29+576#64) .double).permitted s.mem = true
  doubled : (Access.read (s.reg 29+288#64) .double).permitted s.mem = true
  infinity : (Access.read (s.reg 29) .double).permitted s.mem = true
  first : (Access.read (s.reg 10) .double).permitted s.mem = true
  second : (Access.read (s.reg 11) .double).permitted s.mem = true
  destination : (Access.write (s.reg 12) .double).permitted s.mem = true

theorem word_grants (s : CPU) (g : WordGrants s) : DataGrants (aesOps selectionWord) s := by
  apply DataGrants.of_fixed_operands _ _ [29#5,10#5,11#5,12#5] (FixedOperands.of_check (by decide +kernel))
  intro op present operand decode
  have address : operand ∈ (aesOps selectionWord).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand :=
    List.mem_filterMap.mpr ⟨op,present,decode⟩
  change operand ∈ [⟨false,29#5,576#64,.double⟩, ⟨false,29#5,288#64,.double⟩,
    ⟨false,29#5,0#64,.double⟩, ⟨false,10#5,0#64,.double⟩, ⟨false,11#5,0#64,.double⟩,
    ⟨true,12#5,0#64,.double⟩] at address
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at address
  rcases address with rfl | rfl | rfl | rfl | rfl | rfl
  · exact g.general
  · exact g.doubled
  · simpa only [DataOperand.access, BitVec.add_zero] using g.infinity
  · simpa only [DataOperand.access, BitVec.add_zero] using g.first
  · simpa only [DataOperand.access, BitVec.add_zero] using g.second
  · simpa only [DataOperand.access, BitVec.add_zero] using g.destination

theorem iteration_grants (s : CPU) (g : WordGrants s) : DataGrants (aesOps iterationCode) s := by
  rw [iterationCode,aesOps,List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨word_grants s g,DataGrants.no_memory _ _ rfl⟩

theorem selected_iteration {initial s : CPU} (placed : Placed initial s)
    (pc : s.pc = Image.selector.addr initial+208#64) (grants : WordGrants s) :
    Path initial s (observations (aesOps iterationCode) s) (execute iterationCode s) := by
  have path := Path.one placed Image.selector exact_iteration pc (iteration_grants s grants)
  rw [run_core] at path
  exact path

end Crypto.BlsG1Add.Standard.RISCV64
