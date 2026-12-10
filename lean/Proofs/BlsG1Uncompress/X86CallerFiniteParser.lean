import Proofs.BlsG1Uncompress.X86CallerFinitePrefix
import Proofs.BlsG1Uncompress.X86StandardParserStack
import Proofs.BlsG1Uncompress.X86ADXParserStack

set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)

def maskedCallerEncoded (s : Cpu) : FieldElement :=
  (callerEncoded s).set 0 ((callerEncoded s)[0] &&& 0x1f)

structure ParserFacts (base : Val) (entry out : Cpu) (bytes : FieldElement) : Prop where
  pc : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  status : out.regs.get .rax = Crypto.BlsFpFromBytes.status bytes
  value : ∀ decoded, Crypto.BlsFpFromBytes.reference bytes = some decoded →
    (readLimbs out.mem (entry.regs.get .rsi)).bytes = decoded

section
open Crypto.BlsFpFromBytes.StandardX86_64
open Crypto.BlsFpCanonical.X86_64 (stack)

set_option maxHeartbeats 300000 in
theorem standard_caller_parser_encoding {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources false base rights s)
    (entryFacts : FinitePrefixFacts false base rights s) :
    let entry := standardParserEntryState (afterMask (callerFiniteState s))
    (readLimbs entry.mem (inputRegion entry).base).bytes = maskedCallerEncoded s := by
  let t := afterMask (callerFiniteState s)
  let i := parserWrapperImage false
  have target : canonical (standardParseAt base) = true := by
    have nonempty : 0 < Crypto.Keccak256.byteLength
      Crypto.BlsFpFromBytes.Standard.x86Instructions := by decide +kernel
    have atTarget := ((caller_code_authority resources i).code 0 nonempty).1
    change canonical (standardParseAt base + 0#64) = true at atTarget
    simpa only [BitVec.add_zero] using atTarget
  have frameEq : Region.mk (t.regs.get .rsp - 176#64) 368 = regionSlice (callerFrame s) 928 368 := by
    have stackEq : t.regs.get .rsp = _ := entryFacts.stack
    rw [stackEq]; unfold regionSlice
    congr 1; bv_omega
  have valid : (Region.mk (t.regs.get .rsp - 176#64) 368).Valid := by
    rw [frameEq]
    exact regionSlice_valid _ 928 368 (caller_frame_valid resources) (by change _ ≤ 1368; decide)
  obtain ⟨source, link, apart⟩ := standard_parser_input_geometry t valid
  have bytes := standard_parser_masked_input (callerFiniteState s) entryFacts.preMaskLive
    entryFacts.access.source entryFacts.access.dest entryFacts.access.apart entryFacts.pc target source link apart
  change (readLimbs (standardParserEntryState t).mem (inputRegion (standardParserEntryState t)).base).bytes = _
  change (readLimbs (standardParserEntryState t).mem (inputRegion (standardParserEntryState t)).base).bytes = _ at bytes
  rw [bytes, read_word_bytes, entryFacts.encoding]
  rfl

theorem paired_standard_caller_parser {base : Val} (a b : StandardParserEntry (standardParseAt base))
    (same : SamePublic a.invocation b.invocation) :
    ∃ x y events, LinkedReplay (completeFamily false base) a.authority a.cpu events x ∧
      LinkedReplay (completeFamily false base) b.authority b.cpu events y ∧
      ParserFacts base a.cpu x a.invocation.bytes ∧ ParserFacts base b.cpu y b.invocation.bytes := by
  let c := a.invocation
  let d := b.invocation
  by_cases accept : c.valid
  · have accept' : d.valid := (public_valid same).mp accept
    have rA := call_ready c accept
    have rB := call_ready d accept'
    obtain ⟨_, _, _, _, runA⟩ := accept_path c accept rA
    obtain ⟨_, _, _, _, runB⟩ := accept_path d accept' rB
    have matchEvents := public_accept same accept accept' runA runB
    have childA := child_standard_parser_family (base := base) runA.linked
    have childB := child_standard_parser_family (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := standard_parser_replay_outer (scope := scope (standardParseAt base) c.cpu)
      (code := standardParserCode (standardParseAt base)) childA
    have liftedB := standard_parser_replay_outer (scope := scope (standardParseAt base) d.cpu)
      (code := standardParserCode (standardParseAt base)) childB
    have vA := standard_parser_success_result c accept
    have vB := standard_parser_success_result d accept'
    have returnA := rA.return_facts
    have returnB := rB.return_facts
    refine ⟨finished c.cpu, finished d.cpu, _, ((liftedA.sumRight _).sumRight _).sumLeft _,
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, vA.1⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, vB.1⟩⟩
    · rw [vA.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept]; rfl
    · rw [vB.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept']; rfl
  · have reject' : ¬d.valid := mt (public_valid same).mpr accept
    obtain ⟨_, _, runA⟩ := reject_path c accept
    obtain ⟨_, _, runB⟩ := reject_path d reject'
    have matchEvents := public_reject same accept reject' runA runB
    have childA := child_standard_parser_family (base := base) runA.linked
    have childB := child_standard_parser_family (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := standard_parser_replay_outer (scope := scope (standardParseAt base) c.cpu)
      (code := standardParserCode (standardParseAt base)) childA
    have liftedB := standard_parser_replay_outer (scope := scope (standardParseAt base) d.cpu)
      (code := standardParserCode (standardParseAt base)) childB
    have returnA := reject_effect c
    have returnB := reject_effect d
    have noneA := (standard_parser_reject_result c accept).1
    have noneB := (standard_parser_reject_result d reject').1
    refine ⟨rejection c.cpu, rejection d.cpu, _, ((liftedA.sumRight _).sumRight _).sumLeft _,
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, ?_⟩⟩
    · rw [returnA.result, Crypto.BlsFpFromBytes.status, noneA]; rfl
    · intro decoded impossible
      rw [noneA] at impossible
      cases impossible
    · rw [returnB.result, Crypto.BlsFpFromBytes.status, noneB]; rfl
    · intro decoded impossible
      rw [noneB] at impossible
      cases impossible

end

section
open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpCanonical.X86_64 (stack)

set_option maxHeartbeats 300000 in
theorem adx_caller_parser_encoding {base : Val} {s : Cpu} {rights : Authority}
    (resources : CallerResources true base rights s)
    (entryFacts : FinitePrefixFacts true base rights s) :
    let entry := adxParserEntryState (afterMask (callerFiniteState s))
    (readLimbs entry.mem (inputRegion entry).base).bytes = maskedCallerEncoded s := by
  let t := afterMask (callerFiniteState s)
  let i := parserWrapperImage true
  have target : canonical (adxParseAt base) = true := by
    have nonempty : 0 < Crypto.Keccak256.byteLength
      Crypto.BlsFpFromBytes.StandardAccelerated.x86Instructions := by decide +kernel
    have atTarget := ((caller_code_authority resources i).code 0 nonempty).1
    change canonical (adxParseAt base + 0#64) = true at atTarget
    simpa only [BitVec.add_zero] using atTarget
  have frameEq : Region.mk (t.regs.get .rsp - 176#64) 368 = regionSlice (callerFrame s) 928 368 := by
    have stackEq : t.regs.get .rsp = _ := entryFacts.stack
    rw [stackEq]; unfold regionSlice
    congr 1; bv_omega
  have valid : (Region.mk (t.regs.get .rsp - 176#64) 368).Valid := by
    rw [frameEq]
    exact regionSlice_valid _ 928 368 (caller_frame_valid resources) (by change _ ≤ 1368; decide)
  obtain ⟨source, link, apart⟩ := adx_parser_input_geometry t valid
  have bytes := adx_parser_masked_input (callerFiniteState s) entryFacts.preMaskLive
    entryFacts.access.source entryFacts.access.dest entryFacts.access.apart entryFacts.pc target source link apart
  change (readLimbs (adxParserEntryState t).mem (inputRegion (adxParserEntryState t)).base).bytes = _
  change (readLimbs (adxParserEntryState t).mem (inputRegion (adxParserEntryState t)).base).bytes = _ at bytes
  rw [bytes, read_word_bytes, entryFacts.encoding]
  rfl

theorem paired_adx_caller_parser {base : Val} (a b : ADXParserEntry (adxParseAt base))
    (same : SamePublic a.invocation b.invocation) :
    ∃ x y events, LinkedReplay (completeFamily true base) a.authority a.cpu events x ∧
      LinkedReplay (completeFamily true base) b.authority b.cpu events y ∧
      ParserFacts base a.cpu x a.invocation.bytes ∧ ParserFacts base b.cpu y b.invocation.bytes := by
  let c := a.invocation
  let d := b.invocation
  by_cases accept : c.valid
  · have accept' : d.valid := (public_valid same).mp accept
    have rA := call_ready c accept
    have rB := call_ready d accept'
    obtain ⟨_, _, _, _, runA⟩ := accept_path c accept rA
    obtain ⟨_, _, _, _, runB⟩ := accept_path d accept' rB
    have matchEvents := public_accept same accept accept' runA runB
    have childA := child_adx_parser_family (base := base) runA.linked
    have childB := child_adx_parser_family (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := parser_replay_outer (scope := scope (adxParseAt base) c.cpu)
      (code := adxParserCode (adxParseAt base)) childA
    have liftedB := parser_replay_outer (scope := scope (adxParseAt base) d.cpu)
      (code := adxParserCode (adxParseAt base)) childB
    have vA := adx_parser_success_result c accept
    have vB := adx_parser_success_result d accept'
    have returnA := rA.return_facts
    have returnB := rB.return_facts
    refine ⟨finished c.cpu, finished d.cpu, _, ((liftedA.sumRight _).sumRight _).sumLeft _,
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, vA.1⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, vB.1⟩⟩
    · rw [vA.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept]; rfl
    · rw [vB.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept']; rfl
  · have reject' : ¬d.valid := mt (public_valid same).mpr accept
    obtain ⟨_, _, runA⟩ := reject_path c accept
    obtain ⟨_, _, runB⟩ := reject_path d reject'
    have matchEvents := public_reject same accept reject' runA runB
    have childA := child_adx_parser_family (base := base) runA.linked
    have childB := child_adx_parser_family (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := parser_replay_outer (scope := scope (adxParseAt base) c.cpu)
      (code := adxParserCode (adxParseAt base)) childA
    have liftedB := parser_replay_outer (scope := scope (adxParseAt base) d.cpu)
      (code := adxParserCode (adxParseAt base)) childB
    have returnA := reject_effect c
    have returnB := reject_effect d
    have noneA := (adx_parser_reject_result c accept).1
    have noneB := (adx_parser_reject_result d reject').1
    refine ⟨rejection c.cpu, rejection d.cpu, _, ((liftedA.sumRight _).sumRight _).sumLeft _,
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, ?_⟩⟩
    · rw [returnA.result, Crypto.BlsFpFromBytes.status, noneA]; rfl
    · intro decoded impossible
      rw [noneA] at impossible
      cases impossible
    · rw [returnB.result, Crypto.BlsFpFromBytes.status, noneB]; rfl
    · intro decoded impossible
      rw [noneB] at impossible
      cases impossible

end

end Crypto.BlsG1Uncompress.X86_64
