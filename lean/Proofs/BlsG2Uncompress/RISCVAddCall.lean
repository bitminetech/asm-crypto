import Proofs.BlsG2Uncompress.RISCVArithmeticFrame
import Proofs.BlsFp2AddStandard.RISCVResult
import Proofs.BlsFp2AddStandard.RISCVTrace

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2AddStandard.RISCV64
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE)

theorem add_path_stable (path : Path a s events t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | segment _ head _ ih => exact (linked_stable head).trans ih

theorem add_ethlib (c : Resources base) :
    (readFp2 (native c.cpu).mem (c.cpu.reg 12#5)).values =
      BlsFp2AddStandard.ethlibReference (readFp2 c.cpu.mem (c.cpu.reg 10#5)).bytes
        (readFp2 c.cpu.mem (c.cpu.reg 11#5)).bytes := by
  have serial := serial_result c
  have canonical (r : Crypto.Baseline.Region)
      (bound : ∀ hi, (readLimbs c.cpu.mem (lane r hi).base).value < modulus) :
      ofLE (coefficients c.cpu r).c0 < modulus ∧ ofLE (coefficients c.cpu r).c1 < modulus := by
    exact ⟨by rw [coefficients, Crypto.BlsFpNeg.ofLE_words]; exact bound false,
      by rw [coefficients, Crypto.BlsFpNeg.ofLE_words]; exact bound true⟩
  obtain ⟨a0,a1⟩ := canonical _ c.leftCanonical
  obtain ⟨b0,b1⟩ := canonical _ c.rightCanonical
  have equation (hi : Bool) :
      (readLimbs (native c.cpu).mem (lane (destination c.cpu) hi).base).value =
        Crypto.BlsFpAdd.ethlibReference (readLimbs c.cpu.mem (lane (left c.cpu) hi).base).bytes
          (readLimbs c.cpu.mem (lane (right c.cpu) hi).base).bytes := by
    rw [serial.mem, serial_words]
    exact Crypto.BlsFpAdd.residues_ethlib _ _ (c.leftCanonical hi) (c.rightCanonical hi)
  have value : coefficientValues (native c.cpu) (destination c.cpu) =
      BlsFp2AddStandard.ethlibReference (coefficients c.cpu (left c.cpu)) (coefficients c.cpu (right c.cpu)) := by
    unfold coefficientValues
    rw [BlsFp2AddStandard.ethlib_agreement _ _ a0 a1 b0 b1]
    exact Prod.ext ((equation false).trans (Crypto.BlsFpAdd.ethlib_agreement _ _ a0 b0))
      ((equation true).trans (Crypto.BlsFpAdd.ethlib_agreement _ _ a1 b1))
  simp only [coefficientValues, coefficients, laneLow, laneHigh, left, right, destination] at value
  exact value

structure AddCall (s t : CPU) : Prop extends ArithmeticFrame s t (scope s) where
  path : Path s s (trace s) t
  value : (readFp2 t.mem (s.reg 12#5)).bytes =
    packed (BlsFp2AddStandard.ethlibReference (readFp2 s.mem (s.reg 10#5)).bytes
      (readFp2 s.mem (s.reg 11#5)).bytes)

theorem run_add (c : Resources base) : AddCall c.cpu (native c.cpu) := by
  have r := serial_result c
  have path := native_path c
  refine ⟨arithmetic_frame (add_path_stable path) r.pc r.zero (r.registers _ (by decide))
    ?_ ⟨r.registers _ (by decide), r.registers _ (by decide)⟩ r.unchanged,
    path, bytes_of_values (add_ethlib c)⟩
  intro i
  apply r.registers
  fin_cases i <;> decide

#print axioms add_path_stable
#print axioms add_ethlib
#print axioms run_add

end Crypto.BlsG2Uncompress.RISCV64
