import Proofs.BlsG1Uncompress.X86ADXParserAuthority
import Proofs.BlsG1Uncompress.X86StandardParserFamily

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)


private theorem parser_grants_outer {outer : Authority} {scope : BorrowScope} {code : Val → Prop} {s : Cpu} {i : Instr} {data}
    (g : PermittedAccesses (parserAuthority outer scope code) s i data) : PermittedAccesses outer s i data := by
  refine ⟨fun p h => ⟨(g.1 p h).1, (g.1 p h).2.1⟩, ?_⟩
  intro a seen p inside
  obtain ⟨address, rights⟩ := g.2 a seen p inside
  refine ⟨address, ?_⟩
  cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true, parserAuthority] at rights ⊢
  all_goals exact rights.1

/-- A child replay under restricted grants runs on the identical machine state
    under the caller grants, with exactly the same instructions and events. -/
theorem standard_parser_replay_outer {base : Val} {outer : Authority} {scope : BorrowScope} {code : Val → Prop}
    {s t : Cpu} {events : List Event}
    (run : LinkedReplay (standardParserFamily base) (parserAuthority outer scope code) s events t) :
    LinkedReplay (standardParserFamily base) outer s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (parser_grants_outer grants) ih

/-- A native multiplication replay uses the multiplication image already
    present in the parser family. -/
theorem standard_multiply_family {base : Val} {rights : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay (standardMultiplyAt base) rights s ops events t) :
    LinkedReplay (standardParserFamily base) rights s events t := by
  have atImage : Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base) = standardMultiplyAt base :=
    standard_parser_multiply_image base
  rw [← atImage] at run
  exact child_standard_parser_family (Crypto.BlsFpFromBytes.StandardX86_64.multiply_linked run)

/-- The actual baseline multiply path has paired observations and both native
    arithmetic results; the child invocations supply their local resources. -/
theorem paired_standard_multiply {base : Val}
    (left right : Crypto.BlsFpMul.X86_64.StandardCall.Invocation (standardMultiplyAt base))
    (same : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers left.cpu right.cpu) :
    ∃ events, LinkedReplay (standardParserFamily base) left.authority left.cpu events
      (execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode left.cpu) ∧
    LinkedReplay (standardParserFamily base) right.authority right.cpu events
      (execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode right.cpu) ∧
    ∃ ansS ansT,
      Crypto.BlsFpMul.X86_64.StandardCall.NativeResult left.cpu (execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode left.cpu) ansS ∧
      Crypto.BlsFpMul.X86_64.StandardCall.NativeResult right.cpu (execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode right.cpu) ansT ∧ events.length ≤ 10000 := by
  let resultS := Crypto.BlsFpMul.X86_64.StandardCall.native_result left.cpu (standardMultiplyAt base) left.inputs left.stackExtent left.resultExtent left.stackResult left.returnCanonical
  let resultT := Crypto.BlsFpMul.X86_64.StandardCall.native_result right.cpu (standardMultiplyAt base) right.inputs right.stackExtent right.resultExtent right.stackResult right.returnCanonical
  have siteS : left.cpu.rip = standardMultiplyAt base + BitVec.ofNat 64 0 := by simpa using left.pc
  have siteT : right.cpu.rip = standardMultiplyAt base + BitVec.ofNat 64 0 := by simpa using right.pc
  obtain ⟨eventsS, runS⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay Crypto.BlsFpMul.X86_64.StandardCall.image_checked siteS left.code left.codeRights
    (Crypto.BlsFpMul.X86_64.StandardCall.call_grants left.inputs left.dataRights) resultS.live
  obtain ⟨eventsT, runT⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay Crypto.BlsFpMul.X86_64.StandardCall.image_checked siteT right.code right.codeRights
    (Crypto.BlsFpMul.X86_64.StandardCall.call_grants right.inputs right.dataRights) resultT.live
  have matchEvents := runS.observes.trans ((Crypto.BlsFpMul.X86_64.StandardCall.public_trace left.inputs right.inputs same).trans runT.observes.symm)
  rw [← matchEvents] at runT
  exact ⟨eventsS, standard_multiply_family runS, standard_multiply_family runT, _, _, resultS, resultT, by rw [runS.event_count]; decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64
