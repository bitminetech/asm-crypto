import Proofs.BlsFp2MulFp.RISCVStep
import Proofs.BlsFp2MulFp.RISCVWrapperFrame

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.BlsFp2Mul (coeffs pairRegion fieldRegion fieldValue read_field_agree coefficientAddress coeff_valid coeff_inside)
open Crypto.Baseline (Region)

def capturedState (s : CPU) := runDecoded capture s
def afterLow (s : CPU) := resultState .low (capturedState s)
def afterBody (s : CPU) := resultState .high (afterLow s)

def bodyEvents (s : CPU) :=
  (observations capture s ++ siteEvents .low (capturedState s)) ++ siteEvents .high (afterLow s)

def parentSpill (s : CPU) : Region := slice (stack s) 80 104

theorem frame_base (s : CPU) : (parentSpill s).base = savedBase s := by
  change s.reg 2 - 192#64 + 80#64 = s.reg 2 - 112#64
  bv_omega

theorem parent_valid {base : Addr} (c : Invocation base) : (parentSpill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 80+104 ≤ 192; decide) (by decide)

theorem inside_parent {base : Addr} (c : Invocation base) {p : Addr} :
    (parentSpill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 80+104 ≤ 192; decide) (by decide) _

theorem child_does_not_touch_parent {base : Addr} (c : Invocation base) (p : Addr)
    (saved : (parentSpill c.cpu).Contains p) : ¬((layout c.cpu).spill).Contains p := by
  intro hit
  apply slices_disjoint (stack c.cpu) 0 80 80 104 c.stackValid (by decide)
    (by change 80+104 ≤ 192; decide) (by decide) (by decide) p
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

theorem captured_scalar {base : Addr} (c : Invocation base) :
    readWords (capturedState c.cpu).mem (layout c.cpu).scalar = readWords c.cpu.mem (layout c.cpu).scalar := by
  apply read_field_agree _ c.scalarValid
  intro q inside
  have saved : ¬ (parentSpill c.cpu).Contains q := fun hit => c.stackSepScalar q ⟨inside_parent c hit, inside⟩
  have outside := caller_outside_delta _ (parent_valid c) q saved
  rw [frame_base] at outside
  unfold capturedState
  rw [(captured c.cpu).memory, spillMemory]
  exact writeWords_outside _ _ _ _ _ outside

structure Body {base : Addr} (c : Invocation base) where
  low : Stage c .low (capturedState c.cpu) (afterLow c.cpu)
  high : Stage c .high (afterLow c.cpu) (afterBody c.cpu)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem run_body {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (bodyEvents c.cpu) (afterBody c.cpu) ∧ Nonempty (Body c) := by
  have origin := enter_wrapper c.cpu c.placed c.grants
  have canLow : fieldValue (capturedState c.cpu).mem (layout c.cpu).scalar < BlsFpNeg.modulus := by
    unfold fieldValue
    rw [captured_scalar c]
    exact c.scalarCanonical
  have enters : (capturedState c.cpu).pc = c.cpu.pc + BitVec.ofNat 64 (prepareOffset .low) := (captured c.cpu).pc
  obtain ⟨a, ⟨low⟩⟩ := one_stage c origin .low (capture_pointers _) enters canLow
  have canHigh : fieldValue (afterLow c.cpu).mem (layout c.cpu).scalar < BlsFpNeg.modulus := by
    exact lt_of_eq_of_lt (keep_scalar (layout_valid c) low.scalar) canLow
  have first := origin.append a
  obtain ⟨b, ⟨high⟩⟩ := one_stage c first .high low.pointers low.pc canHigh
  exact ⟨first.append b, ⟨⟨low, high⟩⟩⟩

theorem body_value {base : Addr} (c : Invocation base) (body : Body c) :
    (coeffs (afterBody c.cpu).mem (layout c.cpu).output).values =
      reference (coeffs c.cpu.mem (layout c.cpu).input).bytes (readWords c.cpu.mem (layout c.cpu).scalar).bytes := by
  have kept := captured_inputs c (layout c.cpu).input c.inputValid c.stackSepInput
  have value := stored (layout_valid c) body.low.scalar body.high.scalar
  change coeffs (capturedState c.cpu).mem (layout c.cpu).input = coeffs c.cpu.mem (layout c.cpu).input at kept
  rw [kept, captured_scalar c] at value
  exact value

end Crypto.BlsFp2MulFp.RISCV64
