import Proofs.BlsG1Mul.RISCVStandardAmbientEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.RISCV64 (poolRegion oneRegion extent)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem clipped_output (s : CPU) (h : EntryOutput (addBase s.pc) s) :
    EntryOutput (addBase (view (scopeAt s) s).pc) (view (scopeAt s) s) := by
  have pc : (view (scopeAt s) s).pc = s.pc := view_pc _ _
  have out : (view (scopeAt s) s).reg 12#5 = s.reg 12#5 := view_register _ _ _
  have stk : entryStack (view (scopeAt s) s) = entryStack s := by simp [entryStack, view_register]
  have lit : entryLiteral (view (scopeAt s) s) = entryLiteral s := by simp [entryLiteral, view_pc]
  have pool (op) : poolRegion ({view (scopeAt s) s with pc := addBase (view (scopeAt s) s).pc} : CPU) op =
      poolRegion ({s with pc := addBase s.pc} : CPU) op := by cases op <;> simp [poolRegion,pc]
  have one : oneRegion ({view (scopeAt s) s with pc := addBase (view (scopeAt s) s).pc} : CPU) =
      oneRegion ({s with pc := addBase s.pc} : CPU) := by simp [oneRegion,pc]
  have code (r) : extent ({view (scopeAt s) s with pc := addBase (view (scopeAt s) s).pc} : CPU) r =
      extent ({s with pc := addBase s.pc} : CPU) r := by cases r <;> simp [extent, Crypto.BlsG1Add.Standard.RISCV64.Image.addr,pc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [out]; exact h.valid
  · rw [out]; exact h.aligned
  · rw [view_mem,out]
    apply clipped_write_window _ _ _ h.valid h.writable
    intro p hp
    exact Or.inl hp
  · rw [stk,out]; exact h.stackAway
  · rw [out,lit]; exact h.literalAway
  · intro op; rw [out,pool]; exact h.poolAway op
  · rw [out,one]; exact h.oneAway
  · intro r; rw [out,code]; exact h.codeAway r

#print axioms clipped_output
end Crypto.BlsG1Mul.Standard.RISCV64
