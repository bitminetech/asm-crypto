import Proofs.BlsFp2MulFp.X86Step
import Proofs.BlsFp2MulFp.X86WrapperFrame

namespace Crypto.BlsFp2MulFp.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Mul (coefficientAddress coeffs fieldRegion pairRegion fieldValue coeff_valid coeff_inside read_field_agree)

def afterLow (s : Cpu) := resultState .low s (captured s)
def afterBody (s : Cpu) := resultState .high s (afterLow s)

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

theorem captured_scalar {base : Val} (c : Invocation base) :
    readWords (byteView (captured c.cpu).mem) (layout c.cpu).scalar =
      readWords (byteView c.cpu.mem) (layout c.cpu).scalar := by
  apply read_field_agree _ c.scalarValid
  intro q inside
  have saved : ¬ (parentSpill c.cpu).Contains q := fun hit =>
    c.stackScalar q ⟨inside_parent c hit, inside⟩
  have outside := caller_outside_delta _ (parent_valid c) q saved
  rw [frame_base] at outside
  rw [capture_memory _ c.live]
  have same := frame_saved_outside .entry c.cpu q outside
  rw [frame_saved_memory] at same
  change some (none, (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).read q) =
    some (none, c.cpu.mem.read q)
  rw [same]

structure Body {base : Val} (c : Invocation base) where
  low : Stage c .low (captured c.cpu) (afterLow c.cpu)
  high : Stage c .high (afterLow c.cpu) (afterBody c.cpu)

structure BodyObservation (s : Cpu) (events : List Event) : Prop where
  proof : ∃ a b,
    SiteObservation .low s (captured s) a ∧ SiteObservation .high s (afterLow s) b ∧
    events = (observations capture s ++ a) ++ b

set_option maxRecDepth 19000 in
set_option maxHeartbeats 6500000 in
theorem run_body {base : Val} (c : Invocation base) :
    ∃ events, Path c.cpu c.authority c.cpu events (afterBody c.cpu) ∧
      Nonempty (Body c) ∧ BodyObservation c.cpu events := by
  have prefixPath := enter_wrapper c
  have canLow : fieldValue (byteView (captured c.cpu).mem) (layout c.cpu).scalar < BlsFpNeg.modulus := by
    unfold fieldValue
    rw [captured_scalar c]
    exact c.scalarCanonical
  have running : (captured c.cpu).ms = none := capture_live _ c.live
  have pc : (captured c.cpu).rip = c.cpu.rip + BitVec.ofNat 64 (prepareOffset .low) := capture_pc _ c.live
  obtain ⟨_, a, ⟨low⟩, obsA⟩ := one_stage c prefixPath .low (pointers_captured _ c.live) pc running canLow
  have first := prefixPath.append a
  have canHigh : fieldValue (byteView (afterLow c.cpu).mem) (layout c.cpu).scalar < BlsFpNeg.modulus :=
    lt_of_eq_of_lt (keep_scalar (layout_valid c) low.scalar) canLow
  obtain ⟨_, b, ⟨high⟩, obsB⟩ := one_stage c first .high low.pointers low.pc low.live canHigh
  exact ⟨_, first.append b, ⟨⟨low, high⟩⟩, ⟨_, _, obsA, obsB, rfl⟩⟩

theorem body_value {base : Val} (c : Invocation base) (body : Body c) :
    (coeffs (byteView (afterBody c.cpu).mem) (layout c.cpu).output).values =
      reference (coeffs (byteView c.cpu.mem) (layout c.cpu).input).bytes
        (readWords (byteView c.cpu.mem) (layout c.cpu).scalar).bytes := by
  have value := stored (layout_valid c) body.low.scalar body.high.scalar
  rw [captured_inputs c, captured_scalar c] at value
  exact value

end Crypto.BlsFp2MulFp.X86_64
