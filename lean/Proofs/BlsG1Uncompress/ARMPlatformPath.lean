import Proofs.BlsG1Uncompress.ARMPlatformScan

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

private theorem fetched_at {base pc : Address} {op : Instr} {routine : Image}
    (fetched : (imageAt base routine).fetch pc = some op) : keepsPlatform op = true := by
  cases routine with
  | wrapper => exact fetched_checked arm64Instructions base pc op 150 wrapper_certificate.1 wrapper_certificate.2 fetched
  | fromBytes part =>
    cases part with
    | parser => exact fetched_checked Crypto.BlsFpFromBytes.Standard.arm64Instructions (fromBytesAt base) pc op 54 parser_certificate.1 parser_certificate.2 fetched
    | multiply => exact fetched_checked Crypto.BlsFpMul.Standard.arm64Instructions _ pc op 456 product_certificate.1 product_certificate.2 fetched
  | multiply => exact fetched_checked Crypto.BlsFpMul.Standard.arm64Instructions (mulAt base) pc op 456 product_certificate.1 product_certificate.2 fetched
  | add => exact fetched_checked Crypto.BlsFpAdd.StandardImage.arm64Instructions (addAt base) pc op 39 addition_certificate.1 addition_certificate.2 fetched
  | sqrt part =>
    cases part with
    | sqrt => exact fetched_checked Crypto.BlsFpSqrt.Standard.arm64Instructions _ pc op 67 sqrt_certificate.1 sqrt_certificate.2 fetched
    | power => exact fetched_checked Crypto.BlsFpPow.Standard.arm64Instructions _ pc op 126 power_certificate.1 power_certificate.2 fetched
    | multiply => exact fetched_checked Crypto.BlsFpMul.Standard.arm64Instructions _ pc op 456 product_certificate.1 product_certificate.2 fetched
  | sign part =>
    cases part with
    | wrapper => exact fetched_checked Crypto.BlsFpSignBit.Standard.arm64Instructions _ pc op 41 sign_certificate.1 sign_certificate.2 fetched
    | canonical => exact fetched_checked Crypto.BlsFpCanonical.Standard.arm64Instructions _ pc op 23 canonical_certificate.1 canonical_certificate.2 fetched
    | multiply => exact fetched_checked Crypto.BlsFpMul.Standard.arm64Instructions _ pc op 456 product_certificate.1 product_certificate.2 fetched
  | negate => exact fetched_checked Crypto.BlsFpNeg.StandardImage.arm64Instructions (negAt base) pc op 34 negate_certificate.1 negate_certificate.2 fetched

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) s events t) : Platform s t := by
  induction walk with
  | nil => exact RegisterFrame.refl _ _
  | step _ _ declared _ _ later => exact (frame_checked _ _ (fetched_at declared)).trans later

end Crypto.BlsG1Uncompress.ARM64
