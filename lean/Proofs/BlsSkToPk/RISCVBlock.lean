import Proofs.BlsSkToPk.RISCVStart
import Proofs.BlsSkToPk.RISCVCopyReplay
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsSkToPk.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsFp12Conjugate (copyWords)

theorem block_effect (xy : Bool) (s : CPU) (count : s.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (sv : (sourceBlock xy s).Valid) (dv : (targetBlock xy s).Valid)
    (sep : (targetBlock xy s).Disjoint (sourceBlock xy s)) :
    let t := copyPrefix s (limbs xy)
    t.mem = copyWords s.mem (s.reg 30#5) (s.reg 29#5) (limbs xy) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 18#64 ∧ t.reg 18#5 = s.reg 18#5 := by
  have f := copy_prefix_registers xy s count _ le_rfl
  refine ⟨copy_prefix_memory xy s count dv sv sep _ le_rfl,
    f.frame _ (by decide) (by decide) (by decide) (by decide),?_,
    f.frame _ (by decide) (by decide) (by decide) (by decide)⟩
  simpa using f.pc

end Crypto.BlsSkToPk.RISCV64
