import Proofs.BlsFp2SquareStandard.RISCVLinked

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

set_option maxRecDepth 16000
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
    let answer := Crypto.BlsFpAdd.addResidues (readLimbs curr.mem (curr.reg 10))
      (readLimbs curr.mem (curr.reg 11))
    Path start curr (observations code curr) out ∧
      out.mem = writeWords curr.mem (curr.reg 12) answer ∧
      out.pc = curr.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = curr.reg 2 ∧ out.reg 10 = 0 := by
  refine ⟨Path.one placed .addition (show checkFragment Image.addition.bytes 0 Crypto.BlsFpAdd.RISCV64.Standard.fullCode = true from by decide +kernel)
    (by simpa using pc) (Crypto.BlsFpAdd.RISCV64.Standard.entry_grants allowed), ?_⟩
  exact Crypto.BlsFpAdd.RISCV64.Standard.entry_serial curr constant left right

theorem execute_subtract {start curr : CPU} (placed : Placed start curr)
    (pc : curr.pc = Image.subtract.addr start)
    (constant : readLimbs curr.mem (curr.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords)
    (allowed : Crypto.BlsFpSub.RISCV64.Standard.EntryGrants curr) :
    let code := Crypto.BlsFpSub.RISCV64.Standard.fullCode
    let out := runDecoded code curr
    let answer := Crypto.BlsFpSub.subtractResidues (readLimbs curr.mem (curr.reg 10))
      (readLimbs curr.mem (curr.reg 11))
    Path start curr (observations code curr) out ∧
      out.mem = writeWords curr.mem (curr.reg 12) answer ∧
      out.pc = curr.reg 1 &&& 18446744073709551614#64 ∧ out.reg 2 = curr.reg 2 ∧ out.reg 10 = 0 := by
  refine ⟨Path.one placed .subtract (show checkFragment Image.subtract.bytes 0 Crypto.BlsFpSub.RISCV64.Standard.fullCode = true from by decide +kernel)
    (by simpa using pc) (Crypto.BlsFpSub.RISCV64.Standard.entry_grants allowed), ?_⟩
  exact Crypto.BlsFpSub.RISCV64.Standard.entry_serial curr constant

end Crypto.BlsFp2SquareStandard.RISCV64
