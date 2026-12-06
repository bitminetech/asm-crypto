import Proofs.BlsG1AddAffine.RISCVLinked

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

theorem execute_add {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.addition.addr start)
    (constant : readLimbs curr.mem (Crypto.BlsFpAdd.RISCV64.constantAddr curr.pc) = modulusWords)
    (left : (readLimbs curr.mem (curr.reg 11)).value < modulus)
    (right : (readLimbs curr.mem (curr.reg 12)).value < modulus)
    (allowed : Crypto.BlsFpAdd.RISCV64.CallGrants curr) :
    let code := Crypto.BlsFpAdd.RISCV64.code
    let out := runDecoded code curr
    let answer := Crypto.BlsFpAdd.addResidues (readLimbs curr.mem (curr.reg 11))
      (readLimbs curr.mem (curr.reg 12))
    Path start curr (observations code curr) out ∧
      out.mem = writeWords curr.mem (curr.reg 10) answer ∧
      out.pc = curr.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = curr.reg 2 := by
  refine ⟨Path.one placed .addition Crypto.BlsFpAdd.RISCV64.checked_image
    (by simpa using pc) (Crypto.BlsFpAdd.RISCV64.call_grants allowed), ?_⟩
  exact Crypto.BlsFpAdd.RISCV64.serial curr constant left right

theorem execute_subtract {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.subtract.addr start)
    (constant : readLimbs curr.mem (Crypto.BlsFpSub.RISCV64.constantAddr curr.pc) = modulusWords)
    (allowed : Crypto.BlsFpSub.RISCV64.CallGrants curr) :
    let code := Crypto.BlsFpSub.RISCV64.code
    let out := runDecoded code curr
    let answer := Crypto.BlsFpSub.subtractResidues (readLimbs curr.mem (curr.reg 11))
      (readLimbs curr.mem (curr.reg 12))
    Path start curr (observations code curr) out ∧
      out.mem = writeWords curr.mem (curr.reg 10) answer ∧
      out.pc = curr.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = curr.reg 2 := by
  refine ⟨Path.one placed .subtract Crypto.BlsFpSub.RISCV64.checked_image
    (by simpa using pc) (Crypto.BlsFpSub.RISCV64.call_grants allowed), ?_⟩
  rw [Crypto.BlsFpSub.RISCV64.code, Crypto.BlsFpSub.RISCV64.lift, Crypto.AES128CTR.RISCV64.run_core]
  exact Crypto.BlsFpSub.RISCV64.serial_effect curr constant

end Crypto.BlsG1AddAffine.RISCV64
