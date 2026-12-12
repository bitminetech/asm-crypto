import Proofs.BlsFp2SubStandard.RISCVABI
import Proofs.BlsFp2SubStandard.EthLibAdapter

namespace Crypto.BlsFp2SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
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
  let b := coefficients s (right s)
  (decodeCoefficient (ofLE a.c0) - decodeCoefficient (ofLE b.c0),
   decodeCoefficient (ofLE a.c1) - decodeCoefficient (ofLE b.c1))

theorem serial_words (s : CPU) (hi : Bool) :
    readLimbs (finalMemory s) (lane (destination s) hi).base = differenceLane s hi := by
  cases hi
  · rw [laneLow]
    change readWords (finalMemory s) (destination s).base = _
    have prior : readWords (finalMemory s) (destination s).base =
        readWords (firstMemory s) (destination s).base := by
      unfold finalMemory
      rw [laneHigh]
      exact original_words (firstMemory s) _ _ _ (lowOutside _)
    rw [prior]
    apply words_from_read
    intro i
    unfold firstMemory
    rw [folded_write]
    exact writeWords_word _ _ _ 6 i.val i.isLt (by decide)
  · change readWords (finalMemory s) (lane (destination s) true).base = _
    apply words_from_read
    intro i
    unfold finalMemory
    rw [folded_write]
    exact writeWords_word _ _ _ 6 i.val i.isLt (by decide)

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
    ethlibReference (coefficients c.cpu (left c.cpu)) (coefficients c.cpu (right c.cpu))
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
  have words (hi : Bool) : readLimbs out.mem (lane (destination c.cpu) hi).base = differenceLane c.cpu hi := by
    rw [agrees_words c.toResources held hi, serial.mem]
    exact serial_words _ _
  have canonical (r : Region) (bound : ∀ hi, (readLimbs c.cpu.mem (lane r hi).base).value < modulus) :
      ofLE (coefficients c.cpu r).c0 < modulus ∧ ofLE (coefficients c.cpu r).c1 < modulus := by
    exact ⟨by rw [coefficients, Crypto.BlsFpNeg.ofLE_words]; exact bound false,
      by rw [coefficients, Crypto.BlsFpNeg.ofLE_words]; exact bound true⟩
  obtain ⟨a0,a1⟩ := canonical _ c.leftCanonical
  obtain ⟨b0,b1⟩ := canonical _ c.rightCanonical
  have equation (hi : Bool) :
      (readLimbs out.mem (lane (destination c.cpu) hi).base).value =
        Crypto.BlsFpSub.ethlibReference (readLimbs c.cpu.mem (lane (left c.cpu) hi).base).bytes
          (readLimbs c.cpu.mem (lane (right c.cpu) hi).base).bytes := by
    rw [words hi]
    exact Crypto.BlsFpSub.residues_ethlib _ _ (c.leftCanonical hi) (c.rightCanonical hi)
  have value : coefficientValues out (destination c.cpu) =
      ethlibReference (coefficients c.cpu (left c.cpu)) (coefficients c.cpu (right c.cpu)) := by
    unfold coefficientValues
    rw [ethlib_agreement _ _ a0 a1 b0 b1]
    exact Prod.ext ((equation false).trans (Crypto.BlsFpSub.ethlib_agreement _ _ a0 b0))
      ((equation true).trans (Crypto.BlsFpSub.ethlib_agreement _ _ a1 b1))
  have reg (r : Reg) : out.reg r = (native c.cpu).reg r := by simp only [CPU.reg, held.registers]
  refine ⟨value, ?_, ?_, held.pc.symm.trans serial.pc, (reg _).trans serial.zero,
    fun r keep => (reg r).trans (serial.registers r keep), ?_⟩
  · rw [value]
    exact decoded_ethlib_agreement _ _ a0 a1 b0 b1
  · intro hi
    have one := value
    unfold coefficientValues at one
    rw [ethlib_agreement _ _ a0 a1 b0 b1] at one
    cases hi
    · rw [Prod.mk.inj one |>.1]
      exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
    · rw [Prod.mk.inj one |>.2]
      exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  · intro p owned outside
    exact (held.memory p owned).symm.trans (serial.unchanged p outside)

end Crypto.BlsFp2SubStandard.RISCV64
