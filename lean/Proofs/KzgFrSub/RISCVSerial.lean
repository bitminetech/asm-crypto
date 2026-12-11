import Proofs.KzgFrSub.RISCVEffects
import Proofs.KzgFrSub.Limbs
import Proofs.ModularAdd.RISCVAccess
import Proofs.RISCV64.Generated.SailKzgFrSubDecode

namespace Crypto.Kzg.FrSub.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (readLimbs flagWord writeLimbs wordAt)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (scalar)

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute stores s
    out.mem = writeLimbs s.mem (s.reg 12#5) (accumulated s) ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0 ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 := by
  simp (config := {decide := true}) [stores, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, accumulated,
    writeLimbs, Crypto.HMACSHA256.ARM64.writeWords, wordAt]
  simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem serial_effect (s : CPU) (pool : readLimbs s.mem (constantAddr s.pc) = modulusWords) :
    let a := readLimbs s.mem (s.reg 10#5)
    let b := readLimbs s.mem (s.reg 11#5)
    let out := execute program s
    out.mem = writeLimbs s.mem (s.reg 12#5) (subtractResidues a b modulusWords) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0 := by
  let a := readLimbs s.mem (s.reg 10#5)
  let b := readLimbs s.mem (s.reg 11#5)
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
  have result : accumulated corrected = subtractResidues a b modulusWords := selected
  obtain ⟨written, stackKept, zero, returned⟩ := stores_effect corrected
  rw [correctedMem, addressMem, reducedMem, correctedPtr, addressPtr, reducedPtr, result] at written
  have stack : (execute stores corrected).reg 2#5 = s.reg 2#5 := by
    exact stackKept.trans (correctedSP.trans (addressSP.trans reducedSP))
  have link : (execute stores corrected).pc = s.reg 1#5 &&& 18446744073709551614#64 := by
    rw [returned, correctedLink, addressLink, reducedLink]
  simpa only [program, execute, List.foldl_append] using
    (show (execute stores corrected).mem = writeLimbs s.mem (s.reg 12#5) (subtractResidues a b modulusWords) ∧
      (execute stores corrected).pc = s.reg 1#5 &&& 18446744073709551614#64 ∧
      (execute stores corrected).reg 2#5 = s.reg 2#5 ∧
      (execute stores corrected).reg 10#5 = 0 from ⟨written, link, stack, zero⟩)

abbrev lift (code : List Op) : List Crypto.AES128CTR.RISCV64.Op :=
  code.map .core

theorem execute_lift (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (lift ops) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change Crypto.P256.ModAdd.RISCV64.execute (lift tail) (i.step s) = execute tail (i.step s)
    exact ih _

end Crypto.Kzg.FrSub.RISCV64
