import Proofs.BlsFpCanonical.X86StandardEqual
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpCanonical.Standard
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event ReadsAgree ReportedAccess)
open Crypto.X86_64.FieldReplay (fetch_agrees loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

private theorem LinkedReplay.scheduled_owned {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (image : ∀ r : Image, ∀ j < byteLength r.bytes,
      scope.protected (Image.address base r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      rights _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := form.memory_effect s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (fun e he => rights e (List.mem_cons_of_mem _ he)) (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees (decoder := r.decoder) before (image r)).trans fetched
    have observed' : r.observes current i = some data := by rw [Image.observes_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

namespace Ambient

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded x86Instructions base cpu
  multiplyImage : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  shares : (outputRegion cpu).Disjoint (inputRegion cpu)
  inputCanonical : (readLimbs cpu.mem (inputRegion cpu).base).value < modulus
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyBase base) = Crypto.BlsFpNeg.modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def Invocation.Environment {base : Val} (c : Invocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu)

private theorem stack_partition {base : Val} (c : Invocation base) {p : Val}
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

private def clippedAuthority {base : Val} (c : Invocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ((codeRegion base).Contains p ∨ (multiplyCodeRegion base).Contains p)⟩

private theorem clipped_permissions {base : Val} (c : Invocation base) :
    ScopedAuthority (scope base c.cpu) (clippedAuthority c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2.elim (fun h => .inl (.inl h)) (fun h => .inl (.inr (.inl h)))⟩

private def clipped {base : Val} (c : Invocation base) : Crypto.BlsFpCanonical.X86_64.StandardCall.Invocation base where
  cpu := c.cpu
  pc := c.pc
  live := c.live
  code := c.code
  multiplyImage := c.multiplyImage
  stackAlign := c.stackAlign
  inputAlign := c.inputAlign
  outputAlign := c.outputAlign
  constantsAlign := c.constantsAlign
  stackValid := c.stackValid
  codeValid := c.codeValid
  calleeValid := c.calleeValid
  inputValid := c.inputValid
  outputValid := c.outputValid
  constantsValid := c.constantsValid
  stackInput := c.stackInput
  stackOutput := c.stackOutput
  stackConstants := c.stackConstants
  stackCode := c.stackCode
  stackCallee := c.stackCallee
  outputCode := c.outputCode
  outputCallee := c.outputCallee
  outputConstants := c.outputConstants
  returnCanonical := c.returnCanonical
  shares := c.shares
  inputCanonical := c.inputCanonical
  modulusImage := c.modulusImage
  inverseImage := c.inverseImage
  authority := clippedAuthority c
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
      .inl (.inr (.inr (.inr (.inr ⟨hp, fun out => c.shares p ⟨out, hp⟩⟩))))⟩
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

def Result {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  Crypto.BlsFpCanonical.X86_64.StandardCall.Result (clipped c) out

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path (clipped c) a b d ∧
      let events := a ++ [callEvent c.cpu] ++ b ++ d
      LinkedSchedule base c.authority env 0 c.cpu events out ∧ events.length ≤ stepBound ∧
        Result c out ∧ ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let small := clipped c
  obtain ⟨a, b, d, path⟩ := native_path small
  have owned := path.linked.borrowed_accesses (clipped_permissions c)
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have full := weaken subset path.linked
  obtain ⟨m, run, memory⟩ := full.scheduled_owned env owned small.code_held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule base c.authority env 0 {c.cpu with mem := c.cpu.mem}
    (a ++ [callEvent c.cpu] ++ b ++ d) {finished c.cpu with mem := m} at run
  rw [initial] at run
  have bound : (a ++ [callEvent c.cpu] ++ b ++ d).length ≤ stepBound := by
    simp only [List.length_append, List.length_singleton, path.wrapper.event_count, path.inner.event_count,
      path.tail.event_count, stepBound, Nat.le_refl]
  exact ⟨_, a, b, d, path, run, bound, transport small memory path.linked.keeps_platform, owned⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule base c.authority env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule base c.authority env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp_canonical_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, run, bound, ends, allowed⟩ := scheduled c env
    exact ⟨out, _, run, bound, ends, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := scheduled b envB
    have trace : a₀ ++ [callEvent a.cpu] ++ a₁ ++ a₂ = b₀ ++ [callEvent b.cpu] ++ b₁ ++ b₂ :=
      public_trace (a := clipped a) (b := clipped b) same left right
    rw [← trace] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_canonical_standard
end Ambient
end Crypto.BlsFpCanonical.X86_64.StandardCall
