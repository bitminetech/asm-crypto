import Proofs.BlsFp2SquareStandard.RISCVStep
import Proofs.BlsFp2SquareStandard.EthLibAdapter
import Proofs.BlsFp2SquareStandard.RISCVWrapperFrame

namespace Crypto.BlsFp2SquareStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.BlsFp2Mul (coeffs pairRegion fieldRegion read_field_agree coefficientAddress coeff_valid coeff_inside)
open Crypto.Baseline (Region)

def capturedState (s : CPU) := runDecoded capture s
def afterSum (s : CPU) := resultState .sum (capturedState s)
def afterDifference (s : CPU) := resultState .difference (afterSum s)
def afterCross (s : CPU) := resultState .cross (afterDifference s)
def afterReal (s : CPU) := resultState .real (afterCross s)
def afterBody (s : CPU) := resultState .imaginary (afterReal s)

def bodyEvents (s : CPU) :=
  ((((observations capture s ++ siteEvents .sum (capturedState s)) ++ siteEvents .difference (afterSum s)) ++
    siteEvents .cross (afterDifference s)) ++ siteEvents .real (afterCross s)) ++ siteEvents .imaginary (afterReal s)

def parentSpill (s : CPU) : Region := slice (stack s) 272 104

theorem frame_base (s : CPU) : (parentSpill s).base = savedBase s := by
  change s.reg 2 - 384#64 + 272#64 = s.reg 2 - 112#64
  bv_omega

theorem parent_valid {base : Addr} (c : Invocation base) : (parentSpill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 272+104 ≤ 384; decide) (by decide)

theorem inside_parent {base : Addr} (c : Invocation base) {p : Addr} :
    (parentSpill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 272+104 ≤ 384; decide) (by decide) _

theorem child_does_not_touch_parent {base : Addr} (c : Invocation base) (p : Addr)
    (saved : (parentSpill c.cpu).Contains p) : ¬((layout c.cpu).leafSpill).Contains p := by
  intro hit
  apply slices_disjoint (stack c.cpu) 0 80 272 104 c.stackValid (by decide)
    (by change 272+104 ≤ 384; decide) (by decide) (by decide) p
  exact ⟨hit, saved⟩

theorem captured_inputs {base : Addr} (c : Invocation base) (p : Addr)
    (valid : (pairRegion p).Valid) (apart : (stack c.cpu).Disjoint (pairRegion p)) :
    coeffs (runDecoded capture c.cpu).mem p = coeffs c.cpu.mem p := by
  have low (i : Fin 2) : readWords (runDecoded capture c.cpu).mem (coefficientAddress p i) =
      readWords c.cpu.mem (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
      apart q ⟨inside_parent c hit, coeff_inside _ valid i _ inside⟩
    have outside := caller_outside_delta _ (parent_valid c) q saved
    rw [frame_base] at outside
    change (runDecoded capture c.cpu).mem.cells q = _
    rw [(captured c.cpu).memory, spillMemory]
    exact writeWords_outside _ _ _ _ _ outside
  have first : readWords (runDecoded capture c.cpu).mem p = readWords c.cpu.mem p := by
    simpa [coefficientAddress] using low 0
  exact congrArg₂ Coefficients.mk first (low 1)

structure Body {base : Addr} (c : Invocation base) where
  sum : Stage c .sum (capturedState c.cpu) (afterSum c.cpu)
  difference : Stage c .difference (afterSum c.cpu) (afterDifference c.cpu)
  cross : Stage c .cross (afterDifference c.cpu) (afterCross c.cpu)
  real : Stage c .real (afterCross c.cpu) (afterReal c.cpu)
  imaginary : Stage c .imaginary (afterReal c.cpu) (afterBody c.cpu)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem run_body {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (bodyEvents c.cpu) (afterBody c.cpu) ∧ Nonempty (Body c) := by
  have origin := enter_wrapper c.cpu c.placed c.grants
  have inputs := c.inputCanonical
  have kept := captured_inputs c (layout c.cpu).input c.inputValid c.stackSepInput
  change (coeffs c.cpu.mem (layout c.cpu).input).canonical at inputs
  rw [← kept] at inputs
  have canSum := initial_ready (layout c.cpu) (capturedState c.cpu).mem inputs
  have enters : (capturedState c.cpu).pc = c.cpu.pc + BitVec.ofNat 64 (prepareOffset .sum) := (captured c.cpu).pc
  obtain ⟨a, ⟨sum⟩⟩ := one_stage c origin .sum (capture_pointers _) enters canSum
  have good := layout_valid c
  have preA := origin.append a
  have canDiff := difference_ready good canSum sum.scalar
  obtain ⟨b, ⟨difference⟩⟩ := one_stage c preA .difference sum.pointers sum.pc canDiff
  have preB := preA.append b
  have canCross := cross_ready good canDiff difference.scalar
  obtain ⟨d, ⟨cross⟩⟩ := one_stage c preB .cross difference.pointers difference.pc canCross
  have preC := preB.append d
  have canReal := real_ready good sum.scalar difference.scalar cross.scalar
  obtain ⟨e, ⟨real⟩⟩ := one_stage c preC .real cross.pointers cross.pc canReal
  have preD := preC.append e
  have canImag := imaginary_ready good cross.scalar real.scalar
  obtain ⟨f, ⟨imaginary⟩⟩ := one_stage c preD .imaginary real.pointers real.pc canImag
  exact ⟨preD.append f, ⟨⟨sum, difference, cross, real, imaginary⟩⟩⟩

theorem body_value {base : Addr} (c : Invocation base) (body : Body c) :
    (coeffs (afterBody c.cpu).mem (layout c.cpu).output).values =
      ethlibReference (coeffs c.cpu.mem (layout c.cpu).input).bytes := by
  have bounds := c.inputCanonical
  change (coeffs c.cpu.mem (layout c.cpu).input).canonical at bounds
  have kept := captured_inputs c (layout c.cpu).input c.inputValid c.stackSepInput
  rw [← kept] at bounds
  have value := square_stored (layout_valid c) body.sum.scalar body.difference.scalar body.cross.scalar
    body.real.scalar body.imaginary.scalar bounds.2
  change coeffs (capturedState c.cpu).mem (layout c.cpu).input = coeffs c.cpu.mem (layout c.cpu).input at kept
  rw [kept] at value
  rw [ethlib_agreement]
  · exact value
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.inputCanonical.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.inputCanonical.2

end Crypto.BlsFp2SquareStandard.RISCV64
