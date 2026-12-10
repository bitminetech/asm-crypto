import Proofs.BlsG1Uncompress.X86ADXParserEntries

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def adxMultiplyAt (base : Val) := base + BitVec.ofInt 64 Crypto.BlsG1Uncompress.ADX.x86MulDelta

/-- A native multiplication replay uses the multiplication image already
    present in the parser family. -/
theorem adx_multiply_family {base : Val} {rights : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.ADX.Replay (adxMultiplyAt base) rights s ops events t) :
    LinkedReplay (adxParserFamily base) rights s events t := by
  have atImage : Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) = adxMultiplyAt base :=
    adx_parser_multiply_image base
  rw [← atImage] at run
  exact child_adx_parser_family (Crypto.BlsFpFromBytes.StandardADXX86_64.multiply_linked run)

/-- The actual ADX multiply path has paired observations and both native
    arithmetic results; the child invocations supply their local resources. -/
theorem paired_adx_multiply {base : Val}
    (left right : Crypto.BlsFpMul.X86_64.ADX.Invocation (adxMultiplyAt base))
    (same : Crypto.BlsFpMul.X86_64.ADX.PublicPointers left.cpu right.cpu) :
    ∃ events, LinkedReplay (adxParserFamily base) left.authority left.cpu events
      (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode left.cpu) ∧
    LinkedReplay (adxParserFamily base) right.authority right.cpu events
      (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode right.cpu) ∧
    ∃ ansS ansT,
      Crypto.BlsFpMul.X86_64.ADX.NativeResult left.cpu (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode left.cpu) ansS ∧
      Crypto.BlsFpMul.X86_64.ADX.NativeResult right.cpu (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode right.cpu) ansT ∧ events.length ≤ 10000 := by
  let resultS := Crypto.BlsFpMul.X86_64.ADX.native_result left.cpu (adxMultiplyAt base) left.inputs left.stackExtent left.resultExtent left.stackResult left.returnCanonical
  let resultT := Crypto.BlsFpMul.X86_64.ADX.native_result right.cpu (adxMultiplyAt base) right.inputs right.stackExtent right.resultExtent right.stackResult right.returnCanonical
  have siteS : left.cpu.rip = adxMultiplyAt base + BitVec.ofNat 64 0 := by simpa using left.pc
  have siteT : right.cpu.rip = adxMultiplyAt base + BitVec.ofNat 64 0 := by simpa using right.pc
  obtain ⟨eventsS, runS⟩ := Crypto.BlsFpMul.X86_64.ADX.fragment_replay Crypto.BlsFpMul.X86_64.ADX.image_checked siteS left.code left.codeRights
    (Crypto.BlsFpMul.X86_64.ADX.call_grants left.inputs left.dataRights) resultS.live
  obtain ⟨eventsT, runT⟩ := Crypto.BlsFpMul.X86_64.ADX.fragment_replay Crypto.BlsFpMul.X86_64.ADX.image_checked siteT right.code right.codeRights
    (Crypto.BlsFpMul.X86_64.ADX.call_grants right.inputs right.dataRights) resultT.live
  have matchEvents := runS.observes.trans ((Crypto.BlsFpMul.X86_64.ADX.public_trace left.inputs right.inputs same).trans runT.observes.symm)
  rw [← matchEvents] at runT
  exact ⟨eventsS, adx_multiply_family runS, adx_multiply_family runT, _, _, resultS, resultT, by rw [runS.event_count]; decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64
