import Proofs.KzgBlobToPoly.X86Linked

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64.Parser

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrFromDigest.X86_64 (stack wideStack)
open Crypto.Kzg.FrFromBytes.X86_64

structure Passing (base : Val) (cpu : Cpu) (authority : Authority) where
  pc : cpu.rip = base
  live : cpu.ms = none
  code : Crypto.X86_64.FieldReplay.loaded Crypto.Kzg.FrFromBytes.x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  codeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

  stackCoverage : ∀ p, (wideStack cpu).Contains p → (scope base cpu).protected p

def projected {base : Val} {cpu : Cpu} {auth : Authority} (h : Passing base cpu auth) :
    Invocation base where
  cpu := cpu
  authority := narrowed (scope base cpu) auth
  pc := h.pc
  live := h.live
  code := h.code
  multiplyImage := h.multiplyImage
  stackAlign := h.stackAlign
  radixAlign := h.radixAlign
  outputAlign := h.outputAlign
  constantsAlign := h.constantsAlign
  stackValid := h.stackValid
  codeValid := h.codeValid
  calleeValid := h.calleeValid
  inputValid := h.inputValid
  radixValid := h.radixValid
  outputValid := h.outputValid
  constantsValid := h.constantsValid
  stackInput := h.stackInput
  outputInput := h.outputInput
  stackRadix := h.stackRadix
  stackOutput := h.stackOutput
  stackConstants := h.stackConstants
  stackCode := h.stackCode
  stackCallee := h.stackCallee
  outputCode := h.outputCode
  outputCallee := h.outputCallee
  outputConstants := h.outputConstants
  outputRadix := h.outputRadix
  returnCanonical := h.returnCanonical
  radixImage := h.radixImage
  modulusImage := h.modulusImage
  inverseImage := h.inverseImage
  codeRights := fun p hit => ⟨(h.codeRights p hit).1, (h.codeRights p hit).2, .inl (.inl hit)⟩
  calleeRights := fun p hit => ⟨(h.calleeRights p hit).1, (h.calleeRights p hit).2, .inl (.inr (.inl hit))⟩
  readInput := fun p hit => ⟨(h.readInput p hit).1, (h.readInput p hit).2, .inl (.inr (.inr (.inr (.inr (.inr hit)))))⟩
  readRadix := fun p hit => ⟨(h.readRadix p hit).1, (h.readRadix p hit).2, .inl (.inr (.inr (.inr (.inr (.inl hit)))))⟩
  readConstants := fun p hit => ⟨(h.readConstants p hit).1, (h.readConstants p hit).2, .inl (.inr (.inr (.inl hit)))⟩
  readStack := fun p hit => ⟨(h.readStack p hit).1, (h.readStack p hit).2, h.stackCoverage p hit⟩
  writeStack := fun p hit => ⟨(h.writeStack p hit).1, (h.writeStack p hit).2, .inl hit⟩
  writeOutput := fun p hit => ⟨(h.writeOutput p hit).1, (h.writeOutput p hit).2, .inr hit⟩
  codeReadOnly := fun p x w => h.codeReadOnly p x.1 w.1
  permissions := ⟨fun _ hit => hit.2, fun _ hit => hit.2, fun _ hit => hit.2⟩

def idle (region : BorrowScope) : Environment region where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idle_replay {base : Val} {auth : Authority} {region : BorrowScope}
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule base auth (idle region) tick s events out) :
    Crypto.Kzg.FrFromBytes.X86_64.LinkedReplay base auth s events out := by
  have same (u : Cpu) : ({u with mem := (idle region).memory 0 u} : Cpu) = u := by cases u; rfl
  induction run with
  | nil => exact .nil _
  | @step tick s t which op events data live got kind observes grants later ih =>
    change Crypto.X86_64.FieldReplay.fetch _ _ _ {s with mem := (idle region).memory 0 s} = some op at got
    rw [same s] at got
    change Crypto.Kzg.FrFromBytes.X86_64.LinkedReplay base auth
      (step op {s with mem := (idle region).memory 0 s}) events t at ih
    rw [same s] at ih
    exact .step live got kind observes grants ih

inductive Trace {base : Val} (c : Invocation base) : List Event → Prop where
  | accept {a b d e} (valid : c.valid) (ran : AcceptPath c a b d e) :
      Trace c (a ++ b ++ edgeEvents c.cpu ++ d ++ e)
  | reject {a b} (valid : ¬c.valid) (ran : RejectPath c a b) : Trace c (a ++ b)

structure Execution {base : Val} {s : Cpu} {auth : Authority} (h : Passing (parserBase base) s auth)
    (events : List Event) (out : Cpu) : Prop where
  path : LinkedReplay (family base) auth s events out
  trace : Trace (projected h) events
  bounded : events.length ≤ stepBound
  result : Result (projected h) out
  frame : ∀ p, ¬(scope (parserBase base) s).exclusive p → out.mem.read p = s.mem.read p

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
theorem execute {base : Val} {s : Cpu} {auth : Authority} (h : Passing (parserBase base) s auth) :
    ∃ out events, Execution h events out := by
  let c := projected h
  let env := idle (scope (parserBase base) s)
  have lift {out : Cpu} {events : List Event}
      (ran : LinkedSchedule (parserBase base) c.authority env 0 c.cpu events out)
      (trace : Trace c events) (budget : events.length ≤ stepBound) (result : Result c out) :
      Execution h events out := by
    have raw := idle_replay ran
    exact ⟨lift_parser auth (scope (parserBase base) s) raw, trace, budget, result,
      fun p away => raw.keeps_unwritable p (fun hit => away hit.2)⟩
  by_cases valid : c.valid
  · obtain ⟨out, a, b, d, e, path, ran, budget, result, _⟩ := run_accept c valid env
    exact ⟨out, _, lift ran (.accept valid path) budget result⟩
  · obtain ⟨out, a, b, path, ran, budget, result, _⟩ := run_reject c valid env
    exact ⟨out, _, lift ran (.reject valid path) budget result⟩

end Crypto.Kzg.BlobToPoly.X86_64.Parser
