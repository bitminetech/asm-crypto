import Proofs.BlsFpAdd.RISCVStandardArithmetic
import Proofs.BlsFpSub.RISCVSerial
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.BlsFpAdd.RISCV64.Standard

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus subLimbs modulusWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub (addLimbs)
open Crypto.BlsFpSub.RISCV64 (execute accumulated readLimbs)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core)

set_option maxRecDepth 8192 in
theorem stores_effect (s : CPU) :
    let out := execute stores s
    out.mem = writeWords s.mem (s.reg 10#5) (accumulated s) ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0#64 ∧
    out.pc = s.reg 1#5 &&& 18446744073709551614#64 := by
  simp (config := {decide := true}) [stores, Crypto.BlsFpSub.RISCV64.stores, execute,
    Crypto.X25519.Add.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, accumulated, writeWords,
    Crypto.BlsFpNeg.ARM64.writeWords, Crypto.HMACSHA256.ARM64.writeWords,
    Crypto.BlsFpNeg.ARM64.nthWord]
  simp [CPU.reg, CPU.put, CPU.write, CPU.advance]

def constantAddr (base : Word) : Word := base + BitVec.ofNat 64 riscvModulusOffset

private theorem invert_select (borrow : Bool) (sum reduced : Words) :
    (if !borrow then reduced else sum) = (if borrow then sum else reduced) := by
  cases borrow <;> rfl

private theorem append_execute (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

private theorem pure_core (ops : List Op) (s : CPU) :
    runDecoded (ops.map .core) s = execute ops s := by
  exact run_core ops s

private theorem steps (s : CPU) :
    runDecoded code s =
      execute stores (execute correction (execute planMask
        (invertBorrow.step (execute borrows (execute locate (execute adds s)))))) := by
  have one (start : CPU) : runDecoded [invertBorrow] start = invertBorrow.step start := rfl
  simp only [code, Crypto.AES128CTR.RISCV64.run_append, pure_core, append_execute, one]

attribute [local irreducible] execute

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem serial (s : CPU) (constant : readLimbs s.mem (constantAddr s.pc) = modulusWords)
    (left : (readLimbs s.mem (s.reg 11#5)).value < modulus)
    (right : (readLimbs s.mem (s.reg 12#5)).value < modulus) :
    let a := readLimbs s.mem (s.reg 11#5)
    let b := readLimbs s.mem (s.reg 12#5)
    let out := runDecoded code s
    out.mem = writeWords s.mem (s.reg 10#5) (addResidues a b) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = 0#64 := by
  let a := readLimbs s.mem (s.reg 11#5)
  let b := readLimbs s.mem (s.reg 12#5)
  let sum := (addLimbs a b).1
  let difference := subLimbs sum modulusWords
  let added := execute adds s
  let addressed := execute locate added
  let compared := execute borrows addressed
  let masked := execute planMask (invertBorrow.step compared)
  let corrected := execute correction masked
  obtain ⟨values, carryFlag, sumMem, sumPC, sumDst, sumReturn, sumSP⟩ := adds_effect s
  have carryZero : added.reg 7#5 = 0#64 := by
    change added.reg 7#5 = flagWord (addLimbs a b).2 at carryFlag
    rwa [add_no_carry a b left right] at carryFlag
  obtain ⟨locatedWords, locatedCarry, clear, address, locateMem, locateDst, locateReturn, locateSP⟩ := locate_effect added
  have addressConst : addressed.reg 11#5 = constantAddr s.pc := by
    rw [address, sumPC]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  have modulusRead : readLimbs addressed.mem (addressed.reg 11#5) = modulusWords := by
    rw [addressConst, locateMem, sumMem]
    exact constant
  obtain ⟨comparedWords, borrowFlag, comparedCarry, comparedAddress, comparedMem, comparedDst,
    comparedReturn, comparedSP⟩ := borrows_effect addressed clear
  rw [locatedWords, values, modulusRead] at borrowFlag
  obtain ⟨maskedWords, mask, maskedClear, maskedAddress, maskedMem, maskedDst,
    maskedReturn, maskedSP⟩ :=
    mask_effect compared (comparedCarry.trans (locatedCarry.trans carryZero)) difference.2 borrowFlag
  obtain ⟨correctedWords, correctedMem, correctedDst, correctedReturn, correctedSP⟩ :=
    correction_effect masked (!difference.2) mask maskedClear
  have availableModulus : readLimbs masked.mem (masked.reg 11#5) = modulusWords := by
    rw [maskedMem, comparedMem, maskedAddress, comparedAddress]
    exact modulusRead
  have selected : accumulated corrected = addResidues a b := by
    rw [correctedWords, maskedWords, comparedWords, locatedWords, values, availableModulus]
    exact invert_select difference.2 sum difference.1
  obtain ⟨written, stackStored, status, returned⟩ := stores_effect corrected
  have memory : corrected.mem = s.mem :=
    correctedMem.trans (maskedMem.trans (comparedMem.trans (locateMem.trans sumMem)))
  have destination : corrected.reg 10#5 = s.reg 10#5 :=
    correctedDst.trans (maskedDst.trans (comparedDst.trans (locateDst.trans sumDst)))
  have link : corrected.reg 1#5 = s.reg 1#5 :=
    correctedReturn.trans (maskedReturn.trans (comparedReturn.trans (locateReturn.trans sumReturn)))
  have stack : corrected.reg 2#5 = s.reg 2#5 :=
    correctedSP.trans (maskedSP.trans (comparedSP.trans (locateSP.trans sumSP)))
  dsimp only
  rw [steps]
  refine ⟨?_, returned.trans (congrArg (· &&& 18446744073709551614#64) link), ?_, ?_⟩
  · change (execute stores corrected).mem = _
    rw [written, memory, destination, selected]
  · change (execute stores corrected).reg 2#5 = s.reg 2#5
    exact stackStored.trans stack
  · exact status

end Crypto.BlsFpAdd.RISCV64.Standard
