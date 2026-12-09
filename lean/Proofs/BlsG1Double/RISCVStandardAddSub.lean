import Proofs.BlsG1Double.RISCVStandardLinked

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

theorem execute_add {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.addition.addr start)
    (constant : readLimbs curr.mem (curr.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset) = modulusWords)
    (left : (readLimbs curr.mem (curr.reg 10)).value < modulus)
    (right : (readLimbs curr.mem (curr.reg 11)).value < modulus)
    (allowed : Crypto.BlsFpAdd.RISCV64.Standard.EntryGrants curr) :
    let code := Crypto.BlsFpAdd.RISCV64.Standard.fullCode
    let out := runDecoded code curr
    let answer := Crypto.BlsFpAdd.addResidues (readLimbs curr.mem (curr.reg 10)) (readLimbs curr.mem (curr.reg 11))
    Path start curr (observations code curr) out ∧ out.mem = writeWords curr.mem (curr.reg 12) answer ∧
      out.pc = curr.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = curr.reg 2 ∧ out.reg 10 = 0#64 := by
  exact ⟨Path.one placed .addition Crypto.BlsFpAdd.RISCV64.Standard.checked_image
    (by simpa using pc) (Crypto.BlsFpAdd.RISCV64.Standard.entry_grants allowed),
    Crypto.BlsFpAdd.RISCV64.Standard.entry_serial curr constant left right⟩

theorem execute_subtract {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.subtract.addr start)
    (constant : readLimbs curr.mem (curr.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords)
    (allowed : Crypto.BlsFpSub.RISCV64.Standard.EntryGrants curr) :
    let code := Crypto.BlsFpSub.RISCV64.Standard.fullCode
    let out := runDecoded code curr
    let answer := Crypto.BlsFpSub.subtractResidues (readLimbs curr.mem (curr.reg 10)) (readLimbs curr.mem (curr.reg 11))
    Path start curr (observations code curr) out ∧ out.mem = writeWords curr.mem (curr.reg 12) answer ∧
      out.pc = curr.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = curr.reg 2 ∧ out.reg 10 = 0#64 := by
  exact ⟨Path.one placed .subtract Crypto.BlsFpSub.RISCV64.Standard.checked_image
    (by simpa using pc) (Crypto.BlsFpSub.RISCV64.Standard.entry_grants allowed),
    Crypto.BlsFpSub.RISCV64.Standard.entry_serial curr constant⟩

end Crypto.BlsG1Double.Standard.RISCV64
