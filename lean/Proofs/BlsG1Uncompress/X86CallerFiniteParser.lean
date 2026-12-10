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
  frame : ∀ p, ¬(Region.mk (entry.regs.get .rsp - 168#64) 168).Contains p →
    ¬(Region.mk (entry.regs.get .rsi) 48).Contains p → out.mem.read p = entry.mem.read p
  value : ∀ decoded, Crypto.BlsFpFromBytes.reference bytes = some decoded →
    (readLimbs out.mem (entry.regs.get .rsi)).bytes = decoded

structure CallerParserFacts (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = base + 0x18f#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  status : out.regs.get .rax = Crypto.BlsFpFromBytes.status (maskedCallerEncoded s)
  checkpoint : BeforeOutput s out
  value : ∀ decoded, Crypto.BlsFpFromBytes.reference (maskedCallerEncoded s) = some decoded →
    (readLimbs out.mem (out.regs.get .rsp)).bytes = decoded

theorem caller_parser_result {fast : Bool} {base : Val} {rights : Authority} {s t entry out : Cpu}
    (res : CallerResources fast base rights s) (checkpoint : BeforeOutput s entry)
    (stageStack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (entryStack : entry.regs.get .rsp = t.regs.get .rsp - 8#64)
    (entryOut : entry.regs.get .rsi = t.regs.get .rsp)
    (entryMem : entry.mem = t.mem.writeSize .q (t.regs.get .rsp - 8#64) (base + 0x18f#64))
    (result : ParserFacts base entry out (maskedCallerEncoded s)) :
    CallerParserFacts base s out := by
  have stack : out.regs.get .rsp = t.regs.get .rsp := by
    rw [result.stack, entryStack]
    bv_omega
  refine ⟨?_, stack.trans stageStack, result.live, result.status, ?_, ?_⟩
  · rw [result.pc, entryStack, entryMem, Crypto.X86_64.read64_write64]
  · have header : out.regs.get .r12 = entry.regs.get .r12 := result.saved 2
    have output : out.regs.get .rbp = entry.regs.get .rbp := result.saved 1
    apply checkpoint.advance output header
    intro p safe
    have geo := parser_stage_geometry stageStack
    have scratch : Region.mk (entry.regs.get .rsp - 168#64) 168 = regionSlice (callerFrame s) 928 168 := by
      rw [entryStack, show t.regs.get .rsp - 8#64 - 168#64 = t.regs.get .rsp - 176#64 by bv_omega]
      exact geo.2.2.2
    have dest : Region.mk (entry.regs.get .rsi) 48 = regionSlice (callerFrame s) 1104 48 := by
      rw [entryOut]; exact geo.2.1
    apply result.frame p
    · rw [scratch]
      exact fun h => safe (caller_local_slice res 928 168 (by decide) _ h)
    · rw [dest]
      exact fun h => safe (caller_local_slice res 1104 48 (by decide) _ h)
  · intro decoded heq
    rw [stack, ← entryOut]
    exact result.value decoded heq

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
      ParserFacts base a.cpu x a.invocation.bytes ∧ ParserFacts base b.cpu y b.invocation.bytes ∧ events.length ≤ 10000 := by
  let c := a.invocation
  let d := b.invocation
  by_cases accept : c.valid
  · have accept' : d.valid := (public_valid same).mp accept
    have rA := call_ready c accept
    have rB := call_ready d accept'
    obtain ⟨early, setup, middle, late, runA⟩ := accept_path c accept rA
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
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, vA.1⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, ?_, vB.1⟩, ?_⟩
    · rw [vA.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept]; rfl
    · exact fun p stk dst => childA.keeps_unwritable p (fun h => (c.permissions.write p h).elim stk dst)
    · rw [vB.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept']; rfl
    · exact fun p stk dst => childB.keeps_unwritable p (fun h => (d.permissions.write p h).elim stk dst)
    · change (early ++ setup ++ edgeEvents c.cpu ++ middle ++ late).length ≤ 10000
      simp only [List.length_append, edgeEvents, List.length_singleton, runA.entry.event_count,
        runA.setup.event_count, runA.child.event_count, runA.tail.event_count]
      decide +kernel
  · have reject' : ¬d.valid := mt (public_valid same).mpr accept
    obtain ⟨early, late, runA⟩ := reject_path c accept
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
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, ?_⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, ?_, ?_⟩, ?_⟩
    · rw [returnA.result, Crypto.BlsFpFromBytes.status, noneA]; rfl
    · exact fun p stk dst => childA.keeps_unwritable p (fun h => (c.permissions.write p h).elim stk dst)
    · intro decoded impossible
      rw [noneA] at impossible
      cases impossible
    · rw [returnB.result, Crypto.BlsFpFromBytes.status, noneB]; rfl
    · exact fun p stk dst => childB.keeps_unwritable p (fun h => (d.permissions.write p h).elim stk dst)
    · intro decoded impossible
      rw [noneB] at impossible
      cases impossible
    · change (early ++ late).length ≤ 10000
      simp only [List.length_append, runA.entry.event_count, runA.tail.event_count]
      decide +kernel

set_option maxHeartbeats 400000 in
theorem standard_caller_parser_paired {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources false base rightsA a) (right : CallerResources false base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64) :
    ∃ x y events,
      LinkedReplay (completeFamily false base) (callerAuthority false base a rightsA) a events x ∧
      LinkedReplay (completeFamily false base) (callerAuthority false base b rightsB) b events y ∧
      CallerParserFacts base a x ∧ CallerParserFacts base b y ∧ events.length ≤ 10100 := by
  obtain ⟨events, pa, pb, fa, fb, prefixCount⟩ :=
    caller_finite_prefix_paired left right stackEq inputEq header compressed finite
  let ta := afterMask (callerFiniteState a)
  let tb := afterMask (callerFiniteState b)
  let ea := standardParserEntryState ta
  let eb := standardParserEntryState tb
  let ca := standardCallerParser left fa.stack fa.pc fa.live pa
  let cb := standardCallerParser right fb.stack fb.pc fb.live pb
  have cpua : ca.invocation.cpu = ea := rfl
  have ba : ca.invocation.bytes = maskedCallerEncoded a := by
    rw [Invocation.bytes, cpua]
    exact standard_caller_parser_encoding (base := base) (s := a) left fa
  have cpub : cb.invocation.cpu = eb := rfl
  have bb : cb.invocation.bytes = maskedCallerEncoded b := by
    rw [Invocation.bytes, cpub]
    exact standard_caller_parser_encoding (base := base) (s := b) right fb
  have masked : maskedCallerEncoded a = maskedCallerEncoded b := by
    unfold maskedCallerEncoded
    rw [encoded]
  have target : canonical (standardParseAt base) = true := by
    let i := parserWrapperImage false
    have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpFromBytes.Standard.x86Instructions := by
      decide +kernel
    have h := ((caller_code_authority left i).code 0 nonempty).1
    change canonical (standardParseAt base + 0#64) = true at h
    simpa only [BitVec.add_zero] using h
  obtain ⟨_, ia, oa, sa, _, _, _, ma, _⟩ := standard_parser_entry_effect ta fa.pc fa.live target
  obtain ⟨_, ib, ob, sb, _, _, _, mb, _⟩ := standard_parser_entry_effect tb fb.pc fb.live target
  have preStack : ta.regs.get .rsp = tb.regs.get .rsp :=
    fa.stack.trans ((congrArg (fun v => v - 264#64) stackEq).trans fb.stack.symm)
  have same : SamePublic ca.invocation cb.invocation := by
    unfold SamePublic
    rw [cpua, cpub]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ea.regs.get .rsp = eb.regs.get .rsp
      rw [sa, sb, preStack]
    · change ea.regs.get .rdi = eb.regs.get .rdi
      rw [ia, ib, preStack]
    · change ea.regs.get .rsi = eb.regs.get .rsi
      rw [oa, ob, preStack]
    · change ea.mem.readSize .q (ea.regs.get .rsp) = eb.mem.readSize .q (eb.regs.get .rsp)
      change ea.mem = _ at ma
      change eb.mem = _ at mb
      change ea.regs.get .rsp = _ at sa
      change eb.regs.get .rsp = _ at sb
      rw [ma, mb, sa, sb]
      simp only [Crypto.X86_64.read64_write64]
    · unfold Invocation.valid
      rw [ba, bb, masked]
  obtain ⟨x, y, tail, xa, yb, ra, rb, childCount⟩ := paired_standard_caller_parser ca cb same
  rw [ba] at ra
  rw [bb] at rb
  exact ⟨x, y, _, pa.append xa, pb.append yb,
    caller_parser_result left fa.checkpoint fa.stack sa oa ma ra,
    caller_parser_result right fb.checkpoint fb.stack sb ob mb rb,
    by simp only [List.length_append]; omega⟩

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
      ParserFacts base a.cpu x a.invocation.bytes ∧ ParserFacts base b.cpu y b.invocation.bytes ∧ events.length ≤ 10000 := by
  let c := a.invocation
  let d := b.invocation
  by_cases accept : c.valid
  · have accept' : d.valid := (public_valid same).mp accept
    have rA := call_ready c accept
    have rB := call_ready d accept'
    obtain ⟨early, setup, middle, late, runA⟩ := accept_path c accept rA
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
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, vA.1⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, ?_, vB.1⟩, ?_⟩
    · rw [vA.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept]; rfl
    · exact fun p stk dst => childA.keeps_unwritable p (fun h => (c.permissions.write p h).elim stk dst)
    · rw [vB.2, Crypto.BlsFpFromBytes.status, Crypto.BlsFpFromBytes.reference_valid _ accept']; rfl
    · exact fun p stk dst => childB.keeps_unwritable p (fun h => (d.permissions.write p h).elim stk dst)
    · change (early ++ setup ++ edgeEvents c.cpu ++ middle ++ late).length ≤ 10000
      simp only [List.length_append, edgeEvents, List.length_singleton, runA.entry.event_count,
        runA.setup.event_count, runA.child.event_count, runA.tail.event_count]
      decide +kernel
  · have reject' : ¬d.valid := mt (public_valid same).mpr accept
    obtain ⟨early, late, runA⟩ := reject_path c accept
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
      ((liftedB.sumRight _).sumRight _).sumLeft _, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, ?_⟩,
      ⟨returnB.pc, returnB.stack, returnB.live, returnB.saved, ?_, ?_, ?_⟩, ?_⟩
    · rw [returnA.result, Crypto.BlsFpFromBytes.status, noneA]; rfl
    · exact fun p stk dst => childA.keeps_unwritable p (fun h => (c.permissions.write p h).elim stk dst)
    · intro decoded impossible
      rw [noneA] at impossible
      cases impossible
    · rw [returnB.result, Crypto.BlsFpFromBytes.status, noneB]; rfl
    · exact fun p stk dst => childB.keeps_unwritable p (fun h => (d.permissions.write p h).elim stk dst)
    · intro decoded impossible
      rw [noneB] at impossible
      cases impossible
    · change (early ++ late).length ≤ 10000
      simp only [List.length_append, runA.entry.event_count, runA.tail.event_count]
      decide +kernel

set_option maxHeartbeats 400000 in
theorem adx_caller_parser_paired {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources true base rightsA a) (right : CallerResources true base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64) :
    ∃ x y events,
      LinkedReplay (completeFamily true base) (callerAuthority true base a rightsA) a events x ∧
      LinkedReplay (completeFamily true base) (callerAuthority true base b rightsB) b events y ∧
      CallerParserFacts base a x ∧ CallerParserFacts base b y ∧ events.length ≤ 10100 := by
  obtain ⟨events, pa, pb, fa, fb, prefixCount⟩ :=
    caller_finite_prefix_paired left right stackEq inputEq header compressed finite
  let ta := afterMask (callerFiniteState a)
  let tb := afterMask (callerFiniteState b)
  let ea := adxParserEntryState ta
  let eb := adxParserEntryState tb
  let ca := adxCallerParser left fa.stack fa.pc fa.live pa
  let cb := adxCallerParser right fb.stack fb.pc fb.live pb
  have cpua : ca.invocation.cpu = ea := rfl
  have ba : ca.invocation.bytes = maskedCallerEncoded a := by
    rw [Invocation.bytes, cpua]
    exact adx_caller_parser_encoding (base := base) (s := a) left fa
  have cpub : cb.invocation.cpu = eb := rfl
  have bb : cb.invocation.bytes = maskedCallerEncoded b := by
    rw [Invocation.bytes, cpub]
    exact adx_caller_parser_encoding (base := base) (s := b) right fb
  have masked : maskedCallerEncoded a = maskedCallerEncoded b := by
    unfold maskedCallerEncoded
    rw [encoded]
  have target : canonical (adxParseAt base) = true := by
    let i := parserWrapperImage true
    have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpFromBytes.StandardAccelerated.x86Instructions := by
      decide +kernel
    have h := ((caller_code_authority left i).code 0 nonempty).1
    change canonical (adxParseAt base + 0#64) = true at h
    simpa only [BitVec.add_zero] using h
  obtain ⟨_, ia, oa, sa, _, _, _, ma, _⟩ := adx_parser_entry_effect ta fa.pc fa.live target
  obtain ⟨_, ib, ob, sb, _, _, _, mb, _⟩ := adx_parser_entry_effect tb fb.pc fb.live target
  have preStack : ta.regs.get .rsp = tb.regs.get .rsp :=
    fa.stack.trans ((congrArg (fun v => v - 264#64) stackEq).trans fb.stack.symm)
  have same : SamePublic ca.invocation cb.invocation := by
    unfold SamePublic
    rw [cpua, cpub]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ea.regs.get .rsp = eb.regs.get .rsp
      rw [sa, sb, preStack]
    · change ea.regs.get .rdi = eb.regs.get .rdi
      rw [ia, ib, preStack]
    · change ea.regs.get .rsi = eb.regs.get .rsi
      rw [oa, ob, preStack]
    · change ea.mem.readSize .q (ea.regs.get .rsp) = eb.mem.readSize .q (eb.regs.get .rsp)
      change ea.mem = _ at ma
      change eb.mem = _ at mb
      change ea.regs.get .rsp = _ at sa
      change eb.regs.get .rsp = _ at sb
      rw [ma, mb, sa, sb]
      simp only [Crypto.X86_64.read64_write64]
    · unfold Invocation.valid
      rw [ba, bb, masked]
  obtain ⟨x, y, tail, xa, yb, ra, rb, childCount⟩ := paired_adx_caller_parser ca cb same
  rw [ba] at ra
  rw [bb] at rb
  exact ⟨x, y, _, pa.append xa, pb.append yb,
    caller_parser_result left fa.checkpoint fa.stack sa oa ma ra,
    caller_parser_result right fb.checkpoint fb.stack sb ob mb rb,
    by simp only [List.length_append]; omega⟩

end

end Crypto.BlsG1Uncompress.X86_64
