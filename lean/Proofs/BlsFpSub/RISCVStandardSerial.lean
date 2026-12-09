import Proofs.BlsFpSub.RISCVStandardPrefix
import Proofs.BlsFpSub.RISCVEffects
import Proofs.BlsFpSub.Limbs
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.ModularAdd.RISCVAccess
import Proofs.RISCV64.Generated.SailBlsFpSubDecode

namespace Crypto.BlsFpSub.RISCV64.Standard

open Crypto.BlsFpSub.RISCV64 (execute readLimbs accumulated difference correction difference_effect correction_effect)
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord writeWords)
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (scalar)

def constantAddr (base : Word) : Word := base + BitVec.ofNat 64 riscvModulusOffset
def program : List Op := difference ++ locate ++ correction ++ stores
set_option maxRecDepth 8192 in
theorem locate_effect (s : CPU) (borrow : Bool) (flag : s.reg 7#5 = flagWord borrow) :
    let out := execute locate s
    accumulated out = accumulated s ∧ out.reg 11#5 = s.pc + BitVec.ofNat 64 (riscvModulusOffset - 164) ∧
      out.reg 7#5 = -flagWord borrow ∧ out.reg 29#5 = 0 ∧ out.mem = s.mem ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [locate, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, accumulated, zero, flag, BitVec.add_assoc, riscvModulusOffset, Crypto.BlsFpSub.StandardImage.riscvModulusOffset]

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute stores s
    out.mem = writeWords s.mem (s.reg 10#5) (accumulated s) ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0#64 ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 := by
  simp (config := {decide := true}) [stores, Crypto.BlsFpSub.RISCV64.stores, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, accumulated,
    writeWords, Crypto.BlsFpNeg.ARM64.writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord]
  simp [CPU.reg, CPU.put, CPU.write, CPU.advance]

private theorem append_execute (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

attribute [local irreducible] difference locate correction stores subtractResidues

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem serial_effect (s : CPU) (pool : readLimbs s.mem (constantAddr s.pc) = modulusWords) :
    let a := readLimbs s.mem (s.reg 11#5)
    let b := readLimbs s.mem (s.reg 12#5)
    let out := execute program s
    out.mem = writeWords s.mem (s.reg 10#5) (subtractResidues a b) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0#64 := by
  let a := readLimbs s.mem (s.reg 11#5)
  let b := readLimbs s.mem (s.reg 12#5)
  let diff := subLimbs a b
  let reduced := execute difference s
  let addressed := execute locate reduced
  let corrected := execute correction addressed
  obtain ⟨difference, bflag, reducedMem, reducedPC, reducedPtr, reducedLink, reducedSP⟩ := difference_effect s
  obtain ⟨operands, address, mask, carry, addressMem, addressPtr, addressLink, addressSP⟩ :=
    locate_effect reduced diff.2 bflag
  have poolAddr : addressed.reg 11#5 = constantAddr s.pc := by
    rw [address, reducedPC]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  obtain ⟨selected, correctedMem, correctedPtr, correctedLink, correctedSP⟩ :=
    correction_effect addressed diff.2 mask carry
  rw [operands, difference, addressMem, reducedMem, poolAddr, pool] at selected
  have result : accumulated corrected = subtractResidues a b := by
    rw [subtractResidues]
    exact selected
  obtain ⟨written, stackReg, status, returned⟩ := stores_effect corrected
  rw [correctedMem, addressMem, reducedMem, correctedPtr, addressPtr, reducedPtr, result] at written
  have stack : (execute stores corrected).reg 2#5 = s.reg 2#5 := by
    exact stackReg.trans (correctedSP.trans (addressSP.trans reducedSP))
  have link : (execute stores corrected).pc = s.reg 1#5 &&& 18446744073709551614#64 := by
    rw [returned, correctedLink, addressLink, reducedLink]
  have run : execute program s = execute stores corrected := by
    simp only [program, append_execute, corrected, addressed, reduced]
  dsimp only
  rw [run]
  exact ⟨written, link, stack, status⟩

abbrev lift (code : List Op) : List Crypto.AES128CTR.RISCV64.Op :=
  code.map .core

theorem execute_lift (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (lift ops) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change Crypto.P256.ModAdd.RISCV64.execute (lift tail) (i.step s) = execute tail (i.step s)
    exact ih _

theorem serial (s : CPU) (pool : readLimbs s.mem (constantAddr s.pc) = modulusWords) :
    let a := readLimbs s.mem (s.reg 11#5)
    let b := readLimbs s.mem (s.reg 12#5)
    let out := Crypto.AES128CTR.RISCV64.runDecoded code s
    out.mem = writeWords s.mem (s.reg 10#5) (subtractResidues a b) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0#64 := by
  have h : Crypto.AES128CTR.RISCV64.runDecoded code s = execute program s := execute_lift program s
  rw [h]
  exact serial_effect s pool

end Crypto.BlsFpSub.RISCV64.Standard
