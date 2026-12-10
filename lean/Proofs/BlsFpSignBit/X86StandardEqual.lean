import Proofs.BlsFpSignBit.X86OwnedSchedule
import Proofs.BlsFpSignBit.X86StandardGrants
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack locals nestedEntry)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.X86_64.FieldReplay (fetch_loaded loaded)
open Crypto.Keccak256 (byteLength)

def branchEvent (s : Cpu) : Event := ((entered s).rip, call, [⟨true, (entered s).regs.get .rsp - 8#64, 8⟩])

def events {base : Val} (c : Invocation base) (start mul back : List Event) :=
  observations beforeCall c.cpu ++ [branchEvent c.cpu] ++
    (start ++ [Crypto.BlsFpCanonical.X86_64.StandardCall.callEvent c.child.cpu] ++ mul ++ back) ++
    observations afterCall (childFinish c)

structure Path {base : Val} (c : Invocation base) (a b d : List Event) : Prop where
  child : Crypto.BlsFpCanonical.X86_64.StandardCall.Path c.child a b d
  result : ChildResult c
  linked : LinkedReplay (family base) c.authority c.cpu (events c a b d) (finished c)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem Invocation.native_path {base : Val} (c : Invocation base) : ∃ a b d, Path c a b d := by
  obtain ⟨a, b, d, child, result⟩ := c.child_path
  have initial : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have ready := entry_facts c.cpu c.live
  have complete : (Crypto.ChaCha20.X86_64.execute beforeCall c.cpu).ms = none :=
    (congrArg Cpu.ms (entry_effect _ c.live)).trans ready.live
  have pre := fragment_replay prefix_checked initial (c.images .wrapper) c.wrapper_code
    (fun e seen access present => c.before_grants seen present) complete
  rw [entry_effect _ c.live] at pre
  have site : (entered c.cpu).rip = base + BitVec.ofNat 64 x86CallOffset :=
    ready.pc.trans (congrArg (· + 21#64) c.pc)
  have callImage := pre.keeps_code c.wrapper_code (c.images .wrapper)
  have actual := fetch_loaded callImage site (by decide) call_decodes
  have edge : LinkedReplay (family base) c.authority (entered c.cpu) [branchEvent c.cpu] (called c.cpu) := by
    refine @LinkedReplay.step Image (family base) c.authority (entered c.cpu) (called c.cpu) .wrapper call [] _
      ready.live ?_ (.branch _) ?_ c.branch_grants (.nil _)
    · exact actual
    · rfl
  have joint := (pre.append edge).append (lift_child child.linked)
  have finalCode := joint.keeps_code c.wrapper_code (c.images .wrapper)
  have suffix := fragment_replay suffix_checked (c.child_return result).1 finalCode c.wrapper_code
    (fun e seen access present => c.after_grants result seen present) (c.return_facts result).live
  exact ⟨a, b, d, child, result, joint.append suffix⟩

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  word : out.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes
  status : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem transport {base : Val} {c : Invocation base} {a b d : List Event} (path : Path c a b d)
    {memory : Mem} (held : KeepsBorrowed (scope base c.cpu) (finished c).mem.read memory.read) :
    Result c {(finished c) with mem := memory} := by
  have ret := c.return_facts path.result
  refine ⟨?_, ret.statusCode, ret.pc, ret.stack, ret.live, ret.saved, path.linked.keeps_platform, ?_⟩
  · have word : memory.readSize .q (outputRegion c.cpu).base =
        (finished c).mem.readSize .q (outputRegion c.cpu).base := by
      apply Mem.readN_congr _ _ _ 8
      intro i within
      apply held
      apply Or.inr
      apply Or.inr
      exact caller_region_contains_offset _ c.outputValid i within
    change memory.readSize .q (outputRegion c.cpu).base = _
    exact word.trans (c.signed_word path.result)
  · intro p inside outside
    exact (held p inside).trans (path.linked.keeps_unwritable p (fun writes => outside (c.permissions.write p writes)))

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

theorem public_trace {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {firstA mulA tailA firstB mulB tailB : List Event}
    (l : Path a firstA mulA tailA) (r : Path b firstB mulB tailB) :
    events a firstA mulA tailA = events b firstB mulB tailB := by
  have loc : locals a.cpu = locals b.cpu := congrArg (· - 104#64) same.1
  have callStack : nestedEntry a.cpu = nestedEntry b.cpu := congrArg (· - 112#64) same.1
  have setup : Crypto.BlsFpCanonical.X86_64.StandardCall.SamePublic a.child b.child := by
    refine ⟨a.ready.stack.trans (callStack.trans b.ready.stack.symm), ?_, ?_, ?_⟩
    · exact a.ready.source.trans (same.2.1.trans b.ready.source.symm)
    · exact a.ready.destination.trans (loc.trans b.ready.destination.symm)
    · exact (child_link a).trans (child_link b).symm
  have nested := Crypto.BlsFpCanonical.X86_64.StandardCall.public_trace setup l.child r.child
  have edge : branchEvent a.cpu = branchEvent b.cpu := by
    unfold branchEvent
    have aa := entry_facts a.cpu a.live
    have bb := entry_facts b.cpu b.live
    rw [aa.pc, bb.pc, a.pc, b.pc, aa.stack, bb.stack, loc]
  have first : observations beforeCall a.cpu = observations beforeCall b.cpu := by
    rw [prefix_events _ a.live, prefix_events _ b.live, a.pc, b.pc, same.1]
  have last : observations afterCall (childFinish a) = observations afterCall (childFinish b) := by
    obtain ⟨pa, sa, _, oa⟩ := a.child_return l.result
    obtain ⟨pb, sb, _, ob⟩ := b.child_return r.result
    rw [suffix_events _ (a.child_return l.result).2.2.1 (a.sign_facts l.result),
      suffix_events _ (b.child_return r.result).2.2.1 (b.sign_facts r.result), pa, pb,
      show stack (childFinish a) = locals a.cpu from sa, show stack (childFinish b) = locals b.cpu from sb, loc,
      oa, ob, same.2.2.1]
  rw [events, events, first, edge, nested, last]

private theorem observation_count (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, rangeEvents, List.length_cons, ih]

def stepBound : Nat := beforeCall.length + 1 + Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound + afterCall.length

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure AmbientInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  childConstantAlign : (childConstantsRegion base).base.toNat % 8 = 0
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  stackValid : (wideStack cpu).Valid
  imageValid : ∀ r, (imageRegion base r).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  childConstantsValid : (childConstantsRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackChildConstants : (wideStack cpu).Disjoint (childConstantsRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputChildConstants : (outputRegion cpu).Disjoint (childConstantsRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readChildConstants : ∀ p, (childConstantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  inputCanonical : (readLimbs cpu.mem (inputRegion cpu).base).value < modulus
  parentModulus : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def AmbientInvocation.Environment {base : Val} (c : AmbientInvocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu)

private theorem stack_partition {base : Val} (c : AmbientInvocation base) {p : Val}
    (hp : (wideStack c.cpu).Contains p) :
    (ownedStack c.cpu).Contains p ∨ (linkageRegion c.cpu).Contains p := by
  have fits := c.stackValid
  change (wideStack c.cpu).base.toNat + 288 ≤ 2 ^ 64 at fits
  have link : (linkageRegion c.cpu).base = (wideStack c.cpu).base + 280#64 := by
    simp [wideStack, linkageRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have offset : ((wideStack c.cpu).base + 280#64).toNat = (wideStack c.cpu).base.toNat + 280 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (wideStack c.cpu).base.toNat + 280 < 2 ^ 64
      omega
  change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 288 at hp
  change ((wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 280) ∨
    ((linkageRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (linkageRegion c.cpu).base.toNat + 8)
  simp only [link, offset]
  omega

private theorem owned_in_stack (s : Cpu) {p : Val} (hp : (ownedStack s).Contains p) :
    (wideStack s).Contains p := by
  change _ ∧ p.toNat < (wideStack s).base.toNat + 280 at hp
  change _ ∧ p.toNat < (wideStack s).base.toNat + 288
  exact ⟨hp.1, by have := hp.2; omega⟩

private def clippedAuthority {base : Val} (c : AmbientInvocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ r, (imageRegion base r).Contains p⟩

private theorem clipped_permissions {base : Val} (c : AmbientInvocation base) :
    Crypto.HMACSHA256.X86_64.ScopedAuthority (scope base c.cpu) (clippedAuthority c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

private def clipped {base : Val} (c : AmbientInvocation base) : Invocation base where
  cpu := c.cpu
  pc := c.pc
  live := c.live
  images := c.images
  stackAlign := c.stackAlign
  inputAlign := c.inputAlign
  outputAlign := c.outputAlign
  childConstantAlign := c.childConstantAlign
  constantAlign := c.constantAlign
  stackValid := c.stackValid
  imageValid := c.imageValid
  inputValid := c.inputValid
  outputValid := c.outputValid
  childConstantsValid := c.childConstantsValid
  constantsValid := c.constantsValid
  stackInput := c.stackInput
  stackOutput := c.stackOutput
  stackChildConstants := c.stackChildConstants
  stackConstants := c.stackConstants
  stackImages := c.stackImages
  outputImages := c.outputImages
  outputInput := c.outputInput
  outputChildConstants := c.outputChildConstants
  outputConstants := c.outputConstants
  returnCanonical := c.returnCanonical
  inputCanonical := c.inputCanonical
  parentModulus := c.parentModulus
  modulusImage := c.modulusImage
  inverseImage := c.inverseImage
  authority := clippedAuthority c
  permissions := clipped_permissions c
  imageRights r p hp := ⟨(c.imageRights r p hp).1, (c.imageRights r p hp).2, ⟨r, hp⟩⟩
  codeReadOnly p exec write := by
    obtain ⟨r, code⟩ := exec.2
    rcases write.2 with frame | output
    · exact c.stackImages r p ⟨owned_in_stack _ frame, code⟩
    · exact c.outputImages r p ⟨output, code⟩
  readInput p hp :=
    ⟨(c.readInput p hp).1, (c.readInput p hp).2,
      .inl (.inr (.inr (.inr (.inr ⟨hp, fun out => c.outputInput p ⟨out, hp⟩⟩))))⟩
  readConstants p hp :=
    ⟨(c.readConstants p hp).1, (c.readConstants p hp).2, .inl (.inr (.inl hp))⟩
  readChildConstants p hp :=
    ⟨(c.readChildConstants p hp).1, (c.readChildConstants p hp).2, .inl (.inr (.inr (.inl hp)))⟩
  readStack p hp :=
    ⟨(c.readStack p hp).1, (c.readStack p hp).2,
      (stack_partition c hp).elim (fun h => .inr (.inl h)) (fun h => .inl (.inr (.inr (.inr (.inl h)))))⟩
  writeStack p hp := ⟨(c.writeStack p hp).1, (c.writeStack p hp).2, .inl hp⟩
  writeOutput p hp := ⟨(c.writeOutput p hp).1, (c.writeOutput p hp).2, .inr hp⟩

def AmbientResult {base : Val} (c : AmbientInvocation base) (out : Cpu) : Prop :=
  Result (clipped c) out

def AmbientSamePublic {base : Val} (a b : AmbientInvocation base) : Prop :=
  SamePublic (clipped a) (clipped b)

private theorem run_call {base : Val} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out a b d, Path (clipped c) a b d ∧
      LinkedSchedule (family base) c.authority env 0 c.cpu (events (clipped c) a b d) out ∧
      (events (clipped c) a b d).length ≤ stepBound ∧ AmbientResult c out ∧
      ∀ e ∈ events (clipped c) a b d, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨a, b, d, path⟩ := (clipped c).native_path
  have own (r : Image) (j : Nat) (within : j < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) j within⟩)
  have owned := path.linked.borrowed_accesses (clipped_permissions c)
  have subset : Crypto.BlsFp6Mul.X86_64.Subset (clipped c).authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have replay := path.linked.sign_bit_weaken subset
  obtain ⟨m, execution, same⟩ := replay.sign_bit_scheduled_owned env owned own 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  change LinkedSchedule (family base) c.authority env 0 {c.cpu with mem := c.cpu.mem}
    (events (clipped c) a b d) {finished (clipped c) with mem := m} at execution
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at execution
  have bound : (events (clipped c) a b d).length ≤ stepBound := by
    simp only [events, List.length_append, List.length_singleton, observation_count, path.child.wrapper.event_count,
      path.child.inner.event_count, path.child.tail.event_count, stepBound, Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound, Nat.le_refl]
  exact ⟨_, a, b, d, path, execution, bound, transport path same, owned⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := AmbientInvocation
  Environment := AmbientInvocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := AmbientResult
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (family base) c.authority env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := AmbientSamePublic

namespace bls_fp_sign_bit_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, ran, bound, result, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace (a := clipped a) (b := clipped b) same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_sign_bit_standard
end Crypto.BlsFpSignBit.X86_64.StandardCall
