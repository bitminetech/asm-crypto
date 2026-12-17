import Proofs.BlsG2Uncompress.ARMMulPlatform
import Proofs.BlsFp2Sqrt.ARMABI

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State Instr)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) s events t) : Platform s t := by
  induction walk with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    apply RegisterFrame.trans _ later
    cases routine with
    | sqrt part =>
      have step : LinkedExecution (BlsFp2Sqrt.ARM64.imageAt (sqrtAt base)) state
          [instructionObservation op state] (Crypto.ChaCha20.ARM64.execute op state) :=
        .step (routine := part) allowed running declared loaded (.nil _ rest.first_running)
      exact BlsFp2Sqrt.ARM64.path_platform step
    | wrapper => exact frame_checked _ _ (fetched_checked arm64Instructions base state.pc op 197
        wrapper_certificate.1 wrapper_certificate.2 declared)
    | fromBytes i =>
      cases i with
      | parser => exact frame_checked _ _ (fetched_checked BlsFpFromBytes.Standard.arm64Instructions
          (fromBytesAt base) state.pc op 54 parser_certificate.1 parser_certificate.2 declared)
      | multiply => exact frame_checked _ _ (fetched_checked BlsFpMul.Standard.arm64Instructions
          _ state.pc op 456 product_certificate.1 product_certificate.2 declared)
    | square i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2SquareStandard.Image.arm64Instructions
          (squareAt base) state.pc op 38 square_certificate.1 square_certificate.2 declared)
      | subtract => exact frame_checked _ _ (fetched_checked BlsFpSub.StandardImage.arm64Instructions
          _ state.pc op 38 sub_certificate.1 sub_certificate.2 declared)
      | addition => exact frame_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions
          _ state.pc op 39 addition_certificate.1 addition_certificate.2 declared)
      | multiply => exact frame_checked _ _ (fetched_checked BlsFpMul.Standard.arm64Instructions
          _ state.pc op 456 product_certificate.1 product_certificate.2 declared)
    | multiply => exact mul_frame base state op declared
    | add i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2AddStandard.Image.arm64Instructions
          (addAt base) state.pc op 16 add_certificate.1 add_certificate.2 declared)
      | scalar => exact frame_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions
          _ state.pc op 39 addition_certificate.1 addition_certificate.2 declared)
    | sign i =>
      cases i with
      | wrapper => exact frame_checked _ _ (fetched_checked BlsFp2SignBit.arm64Instructions
          (signAt base) state.pc op 42 signPair_certificate.1 signPair_certificate.2 declared)
      | sign part =>
        cases part with
        | wrapper => exact frame_checked _ _ (fetched_checked BlsFpSignBit.Standard.arm64Instructions
            _ state.pc op 41 sign_certificate.1 sign_certificate.2 declared)
        | canonical => exact frame_checked _ _ (fetched_checked BlsFpCanonical.Standard.arm64Instructions
            _ state.pc op 23 canonical_certificate.1 canonical_certificate.2 declared)
        | multiply => exact frame_checked _ _ (fetched_checked BlsFpMul.Standard.arm64Instructions
            _ state.pc op 456 product_certificate.1 product_certificate.2 declared)
    | negate => exact frame_checked _ _ (fetched_checked BlsFp2NegStandard.arm64Instructions
        (negAt base) state.pc op 60 neg_certificate.1 neg_certificate.2 declared)

#print axioms path_platform

end Crypto.BlsG2Uncompress.ARM64
