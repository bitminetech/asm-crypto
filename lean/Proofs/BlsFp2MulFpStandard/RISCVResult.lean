import Proofs.BlsFp2MulFpStandard.RISCVABI
import Proofs.BlsFp2MulFpStandard.EthLibAdapter

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def coefficients (s : CPU) (r : Region) : Element :=
  ⟨(readLimbs s.mem (lane r false).base).bytes, (readLimbs s.mem (lane r true).base).bytes⟩

def coefficientValues (s : CPU) (r : Region) : Nat × Nat :=
  ((readLimbs s.mem (lane r false).base).value, (readLimbs s.mem (lane r true).base).value)

def decodedAnswer (s : CPU) :=
  let a := coefficients s (left s)
  let b := (readLimbs s.mem (right s).base).bytes
  (decodeCoefficient (ofLE a.c0) * decodeCoefficient (ofLE b),
   decodeCoefficient (ofLE a.c1) * decodeCoefficient (ofLE b))

theorem agrees_words {base : Addr} (c : Resources base) {t u : CPU}
    (held : BorrowAgreement (scope c.cpu).protected t u) (hi : Bool) :
    readLimbs u.mem (lane (destination c.cpu) hi).base =
      readLimbs t.mem (lane (destination c.cpu) hi).base := by
  let p := (lane (destination c.cpu) hi).base
  change readWords u.mem p = readWords t.mem p
  apply words_from_read
  intro i
  have eq : u.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) = t.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply (held.memory _ (.inr (.inr (lane_inside rfl c.outExtent hi ?_)))).symm
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ (lane_valid rfl c.outExtent hi)
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega
  rw [eq]
  fin_cases i <;> simp [readWords, nthWord]

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : coefficientValues out (destination c.cpu) =
    ethlibReference (coefficients c.cpu (left c.cpu)) ((readLimbs c.cpu.mem (right c.cpu).base).bytes)
  decoded : decode (coefficientValues out (destination c.cpu)) = decodedAnswer c.cpu
  canonical : ∀ hi, (readLimbs out.mem (lane (destination c.cpu) hi).base).value < modulus
  returns : out.pc = c.cpu.reg 1#5
  status : out.reg 10#5 = 0#64
  registers : ∀ r ∈ saved, out.reg r = c.cpu.reg r
  unchanged : ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem verified_result {base : Addr} (c : Call base) {out : CPU}
    (held : BorrowAgreement (scope c.cpu).protected (native c.cpu) out) : Result c out := by
  have serial := serial_result c.toResources
  have words (hi : Bool) := (congrArg Words.value (agrees_words c.toResources held hi)).trans (serial.result hi)
  have a0 : ofLE (coefficients c.cpu (left c.cpu)).c0 < modulus := by
    rw [coefficients, Crypto.BlsFpNeg.ofLE_words]
    exact c.leftCanonical false
  have a1 : ofLE (coefficients c.cpu (left c.cpu)).c1 < modulus := by
    rw [coefficients, Crypto.BlsFpNeg.ofLE_words]
    exact c.leftCanonical true
  have b : ofLE (readLimbs c.cpu.mem (right c.cpu).base).bytes < modulus := by
    rw [Crypto.BlsFpNeg.ofLE_words]
    exact c.rightCanonical
  have value : coefficientValues out (destination c.cpu) =
      ethlibReference (coefficients c.cpu (left c.cpu)) ((readLimbs c.cpu.mem (right c.cpu).base).bytes) := by
    rw [ethlib_agreement _ _ a0 a1 b]
    unfold coefficientValues Crypto.BlsFp2MulFp.reference
    simp only [coefficients, Crypto.BlsFpNeg.ofLE_words]
    exact Prod.ext (words false) (words true)
  have reg (r : Reg) : out.reg r = (native c.cpu).reg r := by simp only [CPU.reg, held.registers]
  refine ⟨value, ?_, ?_, held.pc.symm.trans serial.pc, (reg _).trans serial.zero,
    fun r keep => (reg r).trans (serial.registers r keep), ?_⟩
  · rw [value]
    exact decoded_ethlib_agreement _ _ a0 a1 b
  · intro hi
    have one := value
    unfold coefficientValues at one
    have bounds := canonical_ethlib (coefficients c.cpu (left c.cpu)) (readLimbs c.cpu.mem (right c.cpu).base).bytes
    cases hi
    · rw [Prod.mk.inj one |>.1]
      exact bounds.1
    · rw [Prod.mk.inj one |>.2]
      exact bounds.2
  · intro p owned outside
    exact (held.memory p owned).symm.trans (serial.unchanged p outside)

end Crypto.BlsFp2MulFpStandard.RISCV64
