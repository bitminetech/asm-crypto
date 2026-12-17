import Proofs.BlsG1Uncompress.X86StandardParserResult
import Proofs.BlsG1Uncompress.X86ADXParserResult
import Proofs.BlsG1Uncompress.X86StandardParserEntry
import Proofs.BlsG1Uncompress.X86ADXParserEntry

set_option maxRecDepth 25000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry parserAuthority
  standardParserCode adxParserCode standard_parser_success_result standard_parser_reject_result
  adx_parser_success_result adx_parser_reject_result)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpMul.X86_64 (readLimbs)

structure ParserFacts (entry out : Cpu) (bytes : FieldElement) : Prop where
  pc : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  status : out.regs.get .rax = Crypto.BlsFpFromBytes.status bytes
  frame : ∀ p, ¬(Region.mk (entry.regs.get .rsp - 168#64) 168).Contains p →
    ¬(Region.mk (entry.regs.get .rsi) 48).Contains p → out.mem.read p = entry.mem.read p
  value : ∀ decoded, Crypto.BlsFpFromBytes.reference bytes = some decoded →
    (readLimbs out.mem (entry.regs.get .rsi)).bytes = decoded

private theorem parser_grants_outer {outer : Authority} {scope : BorrowScope} {code : Val → Prop} {s : Cpu} {i : Instr} {data}
    (g : PermittedAccesses (parserAuthority outer scope code) s i data) : PermittedAccesses outer s i data := by
  refine ⟨fun p h => ⟨(g.1 p h).1, (g.1 p h).2.1⟩, ?_⟩
  intro a seen p inside
  obtain ⟨address, rights⟩ := g.2 a seen p inside
  refine ⟨address, ?_⟩
  cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true, parserAuthority] at rights ⊢
  all_goals exact rights.1

theorem parser_outer {ι : Type} {family : Family ι} {outer : Authority} {scope : BorrowScope}
    {code : Val → Prop} {events : List Event}
    (run : LinkedReplay family (parserAuthority outer scope code) s events t) :
    LinkedReplay family outer s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (parser_grants_outer grants) ih

def standardParserFamily (base : Val) : Family Crypto.BlsFpFromBytes.StandardX86_64.Image where
  bytes i := i.bytes
  address i := i.address base
  decoder i := i.decoder
  form := Crypto.BlsFpFromBytes.StandardX86_64.LinkedForm
  observes i := i.observes
  observes_overlay i := i.observes_overlay
  memory_effect shape := shape.memory_effect
  platform shape := shape.platform

theorem standard_parser_linked {events : List Event}
    (run : Crypto.BlsFpFromBytes.StandardX86_64.LinkedReplay base ra s events t) :
    LinkedReplay (standardParserFamily base) ra s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t part i events data live fetched form observed grants _ ih =>
    exact .step (family := standardParserFamily base) (r := part) live fetched form observed grants ih

section
open Crypto.BlsFpFromBytes.StandardX86_64 (SamePublic public_valid public_accept public_reject call_ready accept_path reject_path
  scope finished rejection reject_effect edgeEvents)

theorem paired_standard_caller_parser {base : Val} (a b : StandardParserEntry base)
    (same : SamePublic a.invocation b.invocation) :
    ∃ x y events, LinkedReplay (standardParserFamily base) a.authority a.cpu events x ∧
      LinkedReplay (standardParserFamily base) b.authority b.cpu events y ∧
      ParserFacts a.cpu x a.invocation.bytes ∧ ParserFacts b.cpu y b.invocation.bytes ∧ events.length ≤ 10000 := by
  let c := a.invocation
  let d := b.invocation
  by_cases accept : c.valid
  · have accept' : d.valid := (public_valid same).mp accept
    have rA := call_ready c accept
    have rB := call_ready d accept'
    obtain ⟨early, setup, middle, late, runA⟩ := accept_path c accept rA
    obtain ⟨_, _, _, _, runB⟩ := accept_path d accept' rB
    have matchEvents := public_accept same accept accept' runA runB
    have childA := standard_parser_linked (base := base) runA.linked
    have childB := standard_parser_linked (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := parser_outer (scope := scope base c.cpu)
      (code := standardParserCode base) childA
    have liftedB := parser_outer (scope := scope base d.cpu)
      (code := standardParserCode base) childB
    have vA := standard_parser_success_result c accept
    have vB := standard_parser_success_result d accept'
    have returnA := rA.return_facts
    have returnB := rB.return_facts
    refine ⟨finished c.cpu, finished d.cpu, _, liftedA,
      liftedB, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, vA.1⟩,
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
    have childA := standard_parser_linked (base := base) runA.linked
    have childB := standard_parser_linked (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := parser_outer (scope := scope base c.cpu)
      (code := standardParserCode base) childA
    have liftedB := parser_outer (scope := scope base d.cpu)
      (code := standardParserCode base) childB
    have returnA := reject_effect c
    have returnB := reject_effect d
    have noneA := (standard_parser_reject_result c accept).1
    have noneB := (standard_parser_reject_result d reject').1
    refine ⟨rejection c.cpu, rejection d.cpu, _, liftedA,
      liftedB, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, ?_⟩,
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

end

def adxParserFamily (base : Val) : Family Crypto.BlsFpFromBytes.StandardADXX86_64.Image where
  bytes i := i.bytes
  address i := i.address base
  decoder i := i.decoder
  form := Crypto.BlsFpFromBytes.StandardADXX86_64.LinkedForm
  observes i := i.observes
  observes_overlay i := i.observes_overlay
  memory_effect shape := shape.memory_effect
  platform shape := shape.platform

theorem adx_parser_linked {events : List Event}
    (run : Crypto.BlsFpFromBytes.StandardADXX86_64.LinkedReplay base ra s events t) :
    LinkedReplay (adxParserFamily base) ra s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t part i events data live fetched form observed grants _ ih =>
    exact .step (family := adxParserFamily base) (r := part) live fetched form observed grants ih

section
open Crypto.BlsFpFromBytes.StandardADXX86_64 (SamePublic public_valid public_accept public_reject call_ready accept_path reject_path
  scope finished rejection reject_effect edgeEvents)

theorem paired_adx_caller_parser {base : Val} (a b : ADXParserEntry base)
    (same : SamePublic a.invocation b.invocation) :
    ∃ x y events, LinkedReplay (adxParserFamily base) a.authority a.cpu events x ∧
      LinkedReplay (adxParserFamily base) b.authority b.cpu events y ∧
      ParserFacts a.cpu x a.invocation.bytes ∧ ParserFacts b.cpu y b.invocation.bytes ∧ events.length ≤ 10000 := by
  let c := a.invocation
  let d := b.invocation
  by_cases accept : c.valid
  · have accept' : d.valid := (public_valid same).mp accept
    have rA := call_ready c accept
    have rB := call_ready d accept'
    obtain ⟨early, setup, middle, late, runA⟩ := accept_path c accept rA
    obtain ⟨_, _, _, _, runB⟩ := accept_path d accept' rB
    have matchEvents := public_accept same accept accept' runA runB
    have childA := adx_parser_linked (base := base) runA.linked
    have childB := adx_parser_linked (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := parser_outer (scope := scope base c.cpu)
      (code := adxParserCode base) childA
    have liftedB := parser_outer (scope := scope base d.cpu)
      (code := adxParserCode base) childB
    have vA := adx_parser_success_result c accept
    have vB := adx_parser_success_result d accept'
    have returnA := rA.return_facts
    have returnB := rB.return_facts
    refine ⟨finished c.cpu, finished d.cpu, _, liftedA,
      liftedB, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, vA.1⟩,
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
    have childA := adx_parser_linked (base := base) runA.linked
    have childB := adx_parser_linked (base := base) runB.linked
    rw [← matchEvents] at childB
    have liftedA := parser_outer (scope := scope base c.cpu)
      (code := adxParserCode base) childA
    have liftedB := parser_outer (scope := scope base d.cpu)
      (code := adxParserCode base) childB
    have returnA := reject_effect c
    have returnB := reject_effect d
    have noneA := (adx_parser_reject_result c accept).1
    have noneB := (adx_parser_reject_result d reject').1
    refine ⟨rejection c.cpu, rejection d.cpu, _, liftedA,
      liftedB, ⟨returnA.pc, returnA.stack, returnA.live, returnA.saved, ?_, ?_, ?_⟩,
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

end

#print axioms parser_outer
#print axioms standard_parser_linked
#print axioms paired_standard_caller_parser
#print axioms adx_parser_linked
#print axioms paired_adx_caller_parser

end Crypto.BlsG2Uncompress.X86_64
