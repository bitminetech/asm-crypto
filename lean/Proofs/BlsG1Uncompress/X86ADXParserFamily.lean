import Proofs.BlsG1Uncompress.X86ReplayBridge
import Proofs.BlsG1Uncompress.X86StandardLayout
import Proofs.BlsFpFromBytes.X86ADXStandardLinked

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)

def adxParseAt (base : Val) := base + BitVec.ofInt 64 Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta

def adxWrapperFamily (base : Val) : Family Unit :=
  { wrapperFamily base with bytes := fun _ => Crypto.BlsG1Uncompress.ADX.x86Instructions }

abbrev ADXParserPart := Unit ⊕ Crypto.BlsFpFromBytes.StandardADXX86_64.Image

def adxParserFamily (base : Val) : Family ADXParserPart where
  bytes
    | .inl _ => Crypto.BlsG1Uncompress.ADX.x86Instructions
    | .inr part => part.bytes
  address
    | .inl _ => base
    | .inr part => part.address (adxParseAt base)
  decoder
    | .inl _ => decodeChunk
    | .inr part => part.decoder
  form
    | .inl part => WrapperForm part
    | .inr part => Crypto.BlsFpFromBytes.StandardADXX86_64.LinkedForm part
  observes
    | .inl _ => Crypto.BlsFpNeg.X86_64.localAccesses
    | .inr part => part.observes
  observes_overlay := by
    intro part s m i
    cases part with
    | inl _ => exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i
    | inr part => exact part.observes_overlay s m i
  memory_effect := by
    intro part i shape s m data live observed reads
    cases part with
    | inl part => exact (wrapperFamily base).memory_effect shape s m data live observed reads
    | inr part => exact shape.memory_effect s m data live observed reads
  platform := by
    intro part i shape s live
    cases part with
    | inl part => exact (wrapperFamily base).platform shape s live
    | inr part => exact shape.platform s live

theorem wrapper_adx_parser_family {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (adxWrapperFamily base) rights s events t) :
    LinkedReplay (adxParserFamily base) rights s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := adxParserFamily base) (r := .inl ()) live fetched form observed grants ih

theorem child_adx_parser_family {base : Val} {rights : Authority} {s t : Cpu} {events : List Event}
    (run : Crypto.BlsFpFromBytes.StandardADXX86_64.LinkedReplay (adxParseAt base) rights s events t) :
    LinkedReplay (adxParserFamily base) rights s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t part i events data live fetched form observed grants _ ih =>
    exact .step (family := adxParserFamily base) (r := .inr part) live fetched form observed grants ih

end Crypto.BlsG1Uncompress.X86_64
