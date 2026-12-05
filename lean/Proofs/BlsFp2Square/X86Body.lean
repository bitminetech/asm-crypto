import Proofs.BlsFp2Square.X86Step
import Proofs.BlsFp2Square.X86WrapperFrame

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Mul (coefficientAddress coeffs fieldRegion pairRegion coeff_valid coeff_inside read_field_agree)

def afterSum (s : Cpu) := resultState .sum s (captured s)
def afterDifference (s : Cpu) := resultState .difference s (afterSum s)
def afterCross (s : Cpu) := resultState .cross s (afterDifference s)
def afterReal (s : Cpu) := resultState .real s (afterCross s)
def afterBody (s : Cpu) := resultState .imaginary s (afterReal s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem captured_inputs {base : Val} (c : Invocation base) :
    coeffs (byteView (captured c.cpu).mem) (layout c.cpu).input =
      coeffs (byteView c.cpu.mem) (layout c.cpu).input := by
  have v := c.inputValid
  have words (i : Fin 2) :
      readWords (byteView (captured c.cpu).mem) (coefficientAddress (layout c.cpu).input i) =
        readWords (byteView c.cpu.mem) (coefficientAddress (layout c.cpu).input i) := by
    apply read_field_agree _ (coeff_valid _ v i)
    intro q inside
    have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
      c.stackInput q ⟨inside_parent c hit, coeff_inside _ v i _ inside⟩
    have outside := caller_outside_delta _ (parent_valid c) q saved
    rw [frame_base] at outside
    change (byteView (captured c.cpu).mem).cells q = _
    rw [capture_memory _ c.live]
    have same := frame_saved_outside .entry c.cpu q outside
    rw [frame_saved_memory] at same
    change some (none, (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read q) =
      some (none, c.cpu.mem.read q)
    rw [same]
  have low := words 0
  change readWords (byteView (captured c.cpu).mem) ((layout c.cpu).input + 0#64) =
    readWords (byteView c.cpu.mem) ((layout c.cpu).input + 0#64) at low
  rw [BitVec.add_zero] at low
  exact congrArg₂ Coefficients.mk low (words 1)

structure Body {base : Val} (c : Invocation base) where
  sum : Stage c .sum (captured c.cpu) (afterSum c.cpu)
  difference : Stage c .difference (afterSum c.cpu) (afterDifference c.cpu)
  cross : Stage c .cross (afterDifference c.cpu) (afterCross c.cpu)
  real : Stage c .real (afterCross c.cpu) (afterReal c.cpu)
  imaginary : Stage c .imaginary (afterReal c.cpu) (afterBody c.cpu)

structure BodyObservation (s : Cpu) (authority : Authority) (events : List Event) : Prop where
  proof : ∃ a b d e f,
    SiteObservation .sum s (captured s) authority a ∧ SiteObservation .difference s (afterSum s) authority b ∧
    SiteObservation .cross s (afterDifference s) authority d ∧ SiteObservation .real s (afterCross s) authority e ∧
    SiteObservation .imaginary s (afterReal s) authority f ∧ events = ((((observations capture s ++ a) ++ b) ++ d) ++ e) ++ f

set_option maxRecDepth 19000 in
set_option maxHeartbeats 6500000 in
theorem run_body {base : Val} (c : Invocation base) :
    ∃ events, Path c.cpu c.authority c.cpu events (afterBody c.cpu) ∧
      Nonempty (Body c) ∧ BodyObservation c.cpu c.authority events := by
  have first := enter_wrapper c
  have bounds := c.inputCanonical
  change (coeffs (byteView c.cpu.mem) (layout c.cpu).input).canonical at bounds
  rw [← captured_inputs c] at bounds
  have canSum := initial_ready _ _ bounds
  have running : (captured c.cpu).ms = none := capture_live _ c.live
  have pc : (captured c.cpu).rip = c.cpu.rip + BitVec.ofNat 64 (prepareOffset .sum) := capture_pc _ c.live
  obtain ⟨_, a, ⟨sum⟩, obsA⟩ := one_stage c first .sum (pointers_captured _ c.live) pc running canSum
  have good := layout_valid c
  have preA := first.append a
  have canDiff := difference_ready good canSum sum.scalar
  obtain ⟨_, b, ⟨difference⟩, obsB⟩ := one_stage c preA .difference sum.pointers sum.pc sum.live canDiff
  have preB := preA.append b
  have canCross := cross_ready good canDiff difference.scalar
  obtain ⟨_, d, ⟨cross⟩, obsD⟩ := one_stage c preB .cross difference.pointers difference.pc difference.live canCross
  have preC := preB.append d
  have canReal := real_ready good sum.scalar difference.scalar cross.scalar
  obtain ⟨_, e, ⟨real⟩, obsE⟩ := one_stage c preC .real cross.pointers cross.pc cross.live canReal
  have preD := preC.append e
  have canImag := imaginary_ready good cross.scalar real.scalar
  obtain ⟨_, f, ⟨imaginary⟩, obsF⟩ := one_stage c preD .imaginary real.pointers real.pc real.live canImag
  exact ⟨_, preD.append f, ⟨⟨sum, difference, cross, real, imaginary⟩⟩,
    ⟨_, _, _, _, _, obsA, obsB, obsD, obsE, obsF, rfl⟩⟩

theorem body_value {base : Val} (c : Invocation base) (body : Body c) :
    (coeffs (byteView (afterBody c.cpu).mem) (layout c.cpu).output).values =
      reference (coeffs (byteView c.cpu.mem) (layout c.cpu).input).bytes := by
  have bounds := c.inputCanonical
  change (coeffs (byteView c.cpu.mem) (layout c.cpu).input).canonical at bounds
  rw [← captured_inputs c] at bounds
  have value := square_stored (layout_valid c) body.sum.scalar body.difference.scalar body.cross.scalar
    body.real.scalar body.imaginary.scalar bounds.2
  rw [captured_inputs c] at value
  exact value

end Crypto.BlsFp2Square.X86_64
