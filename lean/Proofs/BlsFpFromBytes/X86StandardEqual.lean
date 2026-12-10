import Proofs.BlsFpFromBytes.X86StandardTrace
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFpFromBytes.StandardX86_64

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.Standard
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read64 platformState savedReg)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (toLE)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

structure AmbientInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : Crypto.X86_64.FieldReplay.loaded x86Instructions base cpu
  multiplyImage : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  parserAlign : (parserRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  parserValid : (parserRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackParser : (wideStack cpu).Disjoint (parserRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputParser : (outputRegion cpu).Disjoint (parserRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readParser : ∀ p, (parserRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  parserImage : readLimbs cpu.mem (parserRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyBase base) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse


def AmbientInvocation.Environment {base : Val} (c : AmbientInvocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu)

private theorem stack_partition {base : Val} (c : AmbientInvocation base) {p : Val}
    (hp : (wideStack c.cpu).Contains p) :
    (ownedStack c.cpu).Contains p ∨ (linkageRegion c.cpu).Contains p := by
  have fits := c.stackValid
  change (wideStack c.cpu).base.toNat + 176 ≤ 2 ^ 64 at fits
  have link : (linkageRegion c.cpu).base = (wideStack c.cpu).base + 168#64 := by
    simp [wideStack, linkageRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have offset : ((wideStack c.cpu).base + 168#64).toNat = (wideStack c.cpu).base.toNat + 168 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (wideStack c.cpu).base.toNat + 168 < 2 ^ 64
      omega
  change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 176 at hp
  change ((wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 168) ∨
    ((linkageRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (linkageRegion c.cpu).base.toNat + 8)
  simp only [link, offset]
  omega

private theorem owned_in_stack (s : Cpu) {p : Val} (hp : (ownedStack s).Contains p) :
    (wideStack s).Contains p := by
  change _ ∧ p.toNat < (wideStack s).base.toNat + 168 at hp
  change _ ∧ p.toNat < (wideStack s).base.toNat + 176
  exact ⟨hp.1, by have := hp.2; omega⟩

private def clippedAuthority {base : Val} (c : AmbientInvocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ((codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p)⟩

private theorem clipped_permissions {base : Val} (c : AmbientInvocation base) :
    ScopedAuthority (scope base c.cpu) (clippedAuthority c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2.elim (fun h => .inl (.inl h)) (fun h => .inl (.inr (.inl h)))⟩

private def clipped {base : Val} (c : AmbientInvocation base) : Crypto.BlsFpFromBytes.StandardX86_64.Invocation base where
  cpu := c.cpu
  pc := c.pc
  live := c.live
  code := c.code
  multiplyImage := c.multiplyImage
  stackAlign := c.stackAlign
  radixAlign := c.radixAlign
  inputAlign := c.inputAlign
  parserAlign := c.parserAlign
  outputAlign := c.outputAlign
  constantsAlign := c.constantsAlign
  stackValid := c.stackValid
  codeValid := c.codeValid
  calleeValid := c.calleeValid
  inputValid := c.inputValid
  radixValid := c.radixValid
  outputValid := c.outputValid
  parserValid := c.parserValid
  constantsValid := c.constantsValid
  stackInput := c.stackInput
  outputInput := c.outputInput
  stackRadix := c.stackRadix
  stackOutput := c.stackOutput
  stackParser := c.stackParser
  stackConstants := c.stackConstants
  stackCode := c.stackCode
  stackCallee := c.stackCallee
  outputCode := c.outputCode
  outputCallee := c.outputCallee
  outputParser := c.outputParser
  outputConstants := c.outputConstants
  outputRadix := c.outputRadix
  returnCanonical := c.returnCanonical
  radixImage := c.radixImage
  parserImage := c.parserImage
  modulusImage := c.modulusImage
  inverseImage := c.inverseImage
  authority := clippedAuthority c
  permissions := clipped_permissions c
  codeRights p hp := ⟨(c.codeRights p hp).1, (c.codeRights p hp).2, .inl hp⟩
  calleeRights p hp := ⟨(c.calleeRights p hp).1, (c.calleeRights p hp).2, .inr hp⟩
  codeReadOnly p exec write := by
    rcases exec.2 with wrapper | callee <;> rcases write.2 with frame | output
    · exact c.stackCode p ⟨owned_in_stack _ frame, wrapper⟩
    · exact c.outputCode p ⟨output, wrapper⟩
    · exact c.stackCallee p ⟨owned_in_stack _ frame, callee⟩
    · exact c.outputCallee p ⟨output, callee⟩
  readInput p hp :=
    ⟨(c.readInput p hp).1, (c.readInput p hp).2,
      .inl (.inr (.inr (.inr (.inr (.inr (.inr hp))))))⟩
  readRadix p hp :=
    ⟨(c.readRadix p hp).1, (c.readRadix p hp).2, .inl (.inr (.inr (.inr (.inr (.inl hp)))))⟩
  readParser p hp :=
    ⟨(c.readParser p hp).1, (c.readParser p hp).2, .inl (.inr (.inr (.inr (.inr (.inr (.inl hp))))))⟩
  readConstants p hp :=
    ⟨(c.readConstants p hp).1, (c.readConstants p hp).2, .inl (.inr (.inr (.inl hp)))⟩
  readStack p hp :=
    ⟨(c.readStack p hp).1, (c.readStack p hp).2,
      (stack_partition c hp).elim (fun h => .inr (.inl h)) (fun h => .inl (.inr (.inr (.inr (.inl h)))))⟩
  writeStack p hp := ⟨(c.writeStack p hp).1, (c.writeStack p hp).2, .inl hp⟩
  writeOutput p hp := ⟨(c.writeOutput p hp).1, (c.writeOutput p hp).2, .inr hp⟩

private theorem weaken {base : Val} {inner outer : Authority} {s t : Cpu} {events}
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    (path : LinkedReplay base inner s events t) : LinkedReplay base outer s events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih


private theorem clipped_subset {base : Val} (c : AmbientInvocation base) :
    Crypto.BlsFp6Mul.X86_64.Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

attribute [local irreducible] reference BlsFpFromBytes.status

def outputEffect {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  (∀ decoded, reference c.bytes = some decoded →
    (readLimbs out.mem (outputRegion c.cpu).base).bytes = decoded) ∧
  (reference c.bytes = none →
    ∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p)

def Result {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  out.regs.get .rax = BlsFpFromBytes.status c.bytes ∧
  outputEffect c out ∧
  out.rip = c.cpu.mem.readSize .q (stack c.cpu) ∧
  out.regs.get .rsp = stack c.cpu + 8#64 ∧
  out.ms = none ∧
  (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
  platformState out = platformState c.cpu ∧
  (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p)

private theorem output_word {base : Val} (c : Invocation base) (ready : CallReady c) (i : Fin 6) (m : Mem)
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    m.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
  have agreement : m.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    apply same
    apply Or.inr
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputValid _ (by change 8 * i.val + j < 48; have := i.isLt; omega)
  rw [agreement, ready.return_facts.memory, byteView_read64, ready.mul_result.memory, ready.destination]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

attribute [local irreducible] called finished multiplied rejection

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem accept_result {base : Val} (c : Invocation base) (valid : c.valid) (ready : CallReady c)
    {events : List Event} (m : Mem)
    (path : LinkedReplay base c.authority c.cpu events (finished c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    Result c {finished c.cpu with mem := m} := by
  have a := output_word c ready 0 m same
  have b := output_word c ready 1 m same
  have d := output_word c ready 2 m same
  have e := output_word c ready 3 m same
  have f := output_word c ready 4 m same
  have g := output_word c ready 5 m same
  have data : readLimbs m (outputRegion c.cpu).base = answer c.cpu := by
    generalize answer c.cpu = result at a b d e f g ⊢
    cases result
    simp [readLimbs, nthWord] at a b d e f g ⊢
    exact ⟨a, b, d, e, f, g⟩
  have returned := ready.return_facts
  refine ⟨returned.status.trans (status_valid _ valid).symm, ?_,
    returned.pc, returned.stack, returned.live, returned.saved, path.keeps_platform, ?_⟩
  · have expected := reference_valid c.bytes valid
    constructor
    · intro decoded accepted
      exact (congrArg Words.bytes data).trans
        (ready.mul_value.trans (Option.some.inj (expected.symm.trans accepted)))
    · intro none
      cases congrArg Option.isSome (expected.symm.trans none)
  · exact fun p held readOnly => (same p held).trans (path.keeps_unwritable p (fun writes => readOnly (c.permissions.write p writes)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem reject_result {base : Val} (c : Invocation base) (invalid : ¬c.valid) {events : List Event} (m : Mem)
    (path : LinkedReplay base c.authority c.cpu events (rejection c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (rejection c.cpu).mem.read m.read) :
    Result c {rejection c.cpu with mem := m} := by
  have r := reject_effect c
  refine ⟨r.result.trans (status_invalid _ (Nat.not_lt.mp invalid)).symm, ?_,
    r.pc, r.stack, r.live, r.saved, path.keeps_platform, ?_⟩
  · constructor
    · intro decoded accepted
      cases congrArg Option.isSome ((reference_invalid c.bytes (Nat.not_lt.mp invalid)).symm.trans accepted)
    · intro _ p inside
      exact (same p (.inr (.inr inside))).trans (reject_no_output_write c p inside)
  · exact fun p held readOnly => (same p held).trans (path.keeps_unwritable p (fun writes => readOnly (c.permissions.write p writes)))

private theorem protect_image {base : Val} (c : Invocation base) (r : Image) (i : Nat)
    (within : i < byteLength r.bytes) :
    (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) := by
  cases r
  · exact .inl (.inl (caller_region_contains_offset _ c.codeValid i within))
  · exact .inl (.inr (.inl (caller_region_contains_offset _ c.calleeValid i within)))


def AmbientInvocation.bytes {base : Val} (c : AmbientInvocation base) :=
  (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes

def AmbientInvocation.valid {base : Val} (c : AmbientInvocation base) :=
  inputValue c.bytes < Crypto.BlsFpNeg.modulus

def AmbientResult {base : Val} (c : AmbientInvocation base) (out : Cpu) : Prop :=
  Result (clipped c) out

def AmbientSamePublic {base : Val} (a b : AmbientInvocation base) : Prop :=
  SamePublic (clipped a) (clipped b)

def stepBound : Nat := (beforeTest ++ [test]).length + validSetup.length + 1 +
  Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + (tail 0).length

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem run_accept {base : Val} (c : AmbientInvocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d e, AcceptPath (clipped c) a b d e ∧ LinkedSchedule base c.authority env 0 c.cpu
      (a ++ b ++ edgeEvents c.cpu ++ d ++ e) out ∧
      (a ++ b ++ edgeEvents c.cpu ++ d ++ e).length ≤ stepBound ∧ AmbientResult c out ∧
      ∀ f ∈ a ++ b ++ edgeEvents c.cpu ++ d ++ e, CallAccess (scope base c.cpu) (ReportedAccess f.1 f.2.1 f.2.2) := by
  have ready := call_ready (clipped c) valid
  obtain ⟨early, setup, middle, late, path⟩ := accept_path (clipped c) valid ready
  have owned := path.linked.borrowed_accesses (clipped_permissions c)
  have replay := weaken (clipped_subset c) path.linked
  obtain ⟨m, actual, same⟩ := replay.scheduled env owned (protect_image (clipped c)) 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule base c.authority env 0 {c.cpu with mem := c.cpu.mem}
    (early ++ setup ++ edgeEvents c.cpu ++ middle ++ late) {finished c.cpu with mem := m} at actual
  rw [initial] at actual
  have count : (early ++ setup ++ edgeEvents c.cpu ++ middle ++ late).length = stepBound := by
    simp only [List.length_append, edgeEvents, List.length_singleton, stepBound, path.entry.event_count,
      path.setup.event_count, path.child.event_count, path.tail.event_count]
  exact ⟨_, early, setup, middle, late, path, actual, count.le, accept_result (clipped c) valid ready m path.linked same,
    owned⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem run_reject {base : Val} (c : AmbientInvocation base) (invalid : ¬c.valid) (env : c.Environment) :
    ∃ out a b, RejectPath (clipped c) a b ∧ LinkedSchedule base c.authority env 0 c.cpu (a ++ b) out ∧
      (a ++ b).length ≤ stepBound ∧ AmbientResult c out ∧
      ∀ f ∈ a ++ b, CallAccess (scope base c.cpu) (ReportedAccess f.1 f.2.1 f.2.2) := by
  obtain ⟨early, late, path⟩ := reject_path (clipped c) invalid
  have owned := path.linked.borrowed_accesses (clipped_permissions c)
  have replay := weaken (clipped_subset c) path.linked
  obtain ⟨m, actual, same⟩ := replay.scheduled env owned (protect_image (clipped c)) 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule base c.authority env 0 {c.cpu with mem := c.cpu.mem}
    (early ++ late) {rejection c.cpu with mem := m} at actual
  rw [initial] at actual
  have count : (early ++ late).length ≤ stepBound := by
    simp only [List.length_append, path.entry.event_count, path.tail.event_count]
    decide +kernel
  exact ⟨_, early, late, path, actual, count, reject_result (clipped c) invalid m path.linked same,
    owned⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := AmbientResult
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := AmbientSamePublic

namespace bls_fp_from_bytes_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, e, _, ran, bound, result, allowed⟩ := run_accept c valid env
      exact ⟨out, _, ran, bound, result, fun f hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed f hit⟩
    · obtain ⟨out, a, b, _, ran, bound, result, allowed⟩ := run_reject c valid env
      exact ⟨out, _, ran, bound, result, fun f hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed f hit⟩
  · intro base a b envA envB same profile
    by_cases hA : a.valid
    · have hB := (public_valid same).mp hA
      obtain ⟨outA, a₀, a₁, a₂, a₃, left, runA, _, _, _⟩ := run_accept a hA envA
      obtain ⟨outB, b₀, b₁, b₂, b₃, right, runB, _, _, _⟩ := run_accept b hB envB
      have trace : a₀ ++ a₁ ++ edgeEvents a.cpu ++ a₂ ++ a₃ =
          b₀ ++ b₁ ++ edgeEvents b.cpu ++ b₂ ++ b₃ := public_accept same hA hB left right
      rw [← trace] at runB
      exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    · have hB : ¬b.valid := fun right => hA ((public_valid same).mpr right)
      obtain ⟨outA, a₀, a₁, left, runA, _, _, _⟩ := run_reject a hA envA
      obtain ⟨outB, b₀, b₁, right, runB, _, _, _⟩ := run_reject b hB envB
      rw [← public_reject same hA hB left right] at runB
      exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_from_bytes_standard
end Crypto.BlsFpFromBytes.StandardX86_64
