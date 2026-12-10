import Proofs.BlsFpSqrt.ARMStandardBody
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)

theorem power_no_output {base : Address} (c : Invocation base) {front events : List InstructionObservation}
    (entry : LinkedExecution (imageAt base) c.cpu front (poweredEntry c.cpu)) {out : State}
    (walk : LinkedExecution (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base)) (powerInvocation c entry).cpu events out) :
    ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(observedAccessEvent e).writes p := by
  intro e found p dest writes
  have access := walk.borrowed_accesses (powerInvocation c entry).permissions e found
  have owns := access.2.1 p writes
  rw [power_invocation_cpu c entry] at owns
  change (Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.ARM64.fullStack (narrowedPower base c.cpu)).Contains p at owns
  rw [narrow_output, narrow_stack] at owns
  have inFrame := child_exclusive c p owns
  exact c.stackOutput p ⟨inFrame, dest⟩

theorem square_no_output {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {out : State} {child : List InstructionObservation}
    (run : Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) (narrowedSquare base s)
      Crypto.BlsFpMul.ARM64.stagedCode child out) :
    ∀ e ∈ child, ∀ p, (outputArea c.cpu).Contains p → ¬(observedAccessEvent e).writes p := by
  intro e found p dest writes
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.multiply) run
    Crypto.BlsFpMul.ARM64.StandardCall.allowedCode
  have access := linked.borrowed_accesses (square_scoped base s) e found
  have owns := access.2.1 p writes
  change (Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
    (Crypto.BlsFpMul.ARM64.StandardCall.resultAddr (squareEntry s))).Contains p ∨
      (Crypto.BlsFpMul.ARM64.StandardCall.stackRegion (squareEntry s)).Contains p at owns
  rw [square_output_region c pow, square_stack_region c pow] at owns
  have inFrame : (frame c.cpu).Contains p := owns.elim (square_inside c) (spill_inside c)
  exact c.stackOutput p ⟨inFrame, dest⟩
end Crypto.BlsFpSqrt.ARM64.Standard
