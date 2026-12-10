import Proofs.BlsFpSignBit.X86OwnedSchedule
import Proofs.BlsFp2SignBit.X86StandardTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_inside)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  word : out.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  status : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  sp : stack out = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem transport {base : Val} {c : Invocation base} {serial : Cpu} {other : Mem}
    (ret : TailResult c serial) (platform : platformState serial = platformState c.cpu)
    (outside : ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p)
    (same : KeepsBorrowed (scope base c.cpu) serial.mem.read other.read) :
    Result c {serial with mem := other} := by
  refine ⟨?_, ret.status, ret.link, ret.sp, ret.live, ret.saved, platform, ?_⟩
  · have word : other.readSize .q (outputRegion c.cpu).base = serial.mem.readSize .q (outputRegion c.cpu).base := by
      apply Mem.readN_congr _ _ _ 8
      intro i fits
      exact same _ (.inr (.inr (caller_region_contains_offset _ c.outputValid i fits)))
    exact word.trans ret.word
  · intro p inside exterior
    exact (same p inside).trans (outside p exterior)

open Crypto.BlsFpNeg (modulus modulusWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure AmbientInvocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r : Image, (imageRegion base r).Valid
  stackValid : (wideStack cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  childConstantsValid : (childPool base).Valid
  constantsValid : (constantPool base).Valid
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  childConstantAlign : (childPool base).base.toNat % 8 = 0
  constantAlign : (constantPool base).base.toNat % 8 = 0
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackChildConstants : (wideStack cpu).Disjoint (childPool base)
  stackConstants : (wideStack cpu).Disjoint (constantPool base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputChildConstants : (outputRegion cpu).Disjoint (childPool base)
  outputConstants : (outputRegion cpu).Disjoint (constantPool base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readChildConstants : ∀ p, (childPool base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantPool base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  lowCanonical : (readLimbs cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readLimbs cpu.mem (coefficient cpu true).base).value < modulus
  parentModulus : readLimbs cpu.mem (constantPool base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def AmbientInvocation.Environment {base : Val} (c : AmbientInvocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu)

private theorem stack_partition {base : Val} (c : AmbientInvocation base) {p : Val}
    (hp : (wideStack c.cpu).Contains p) :
    (ownedStack c.cpu).Contains p ∨ (linkRegion c.cpu).Contains p := by
  have fits := c.stackValid
  change (wideStack c.cpu).base.toNat + 352 ≤ 2 ^ 64 at fits
  have link : (linkRegion c.cpu).base = (wideStack c.cpu).base + 344#64 := by
    rfl
  have offset : ((wideStack c.cpu).base + 344#64).toNat = (wideStack c.cpu).base.toNat + 344 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · change (wideStack c.cpu).base.toNat + 344 < 2 ^ 64
      omega
  change (wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 352 at hp
  simp only [ownedStack, regionSlice, BitVec.add_zero]
  change ((wideStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack c.cpu).base.toNat + 344) ∨
    ((linkRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (linkRegion c.cpu).base.toNat + 8)
  simp only [link, offset]
  omega

private theorem owned_in_stack (s : Cpu) (valid : (wideStack s).Valid) {p : Val} (hp : (ownedStack s).Contains p) :
    (wideStack s).Contains p :=
  regionSlice_inside (wideStack s) 0 344 valid (by change 0 + 344 ≤ 352; decide) p hp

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
  imageValid := c.imageValid
  stackValid := c.stackValid
  inputValid := c.inputValid
  outputValid := c.outputValid
  childConstantsValid := c.childConstantsValid
  constantsValid := c.constantsValid
  stackAlign := c.stackAlign
  inputAlign := c.inputAlign
  outputAlign := c.outputAlign
  childConstantAlign := c.childConstantAlign
  constantAlign := c.constantAlign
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
  lowCanonical := c.lowCanonical
  highCanonical := c.highCanonical
  parentModulus := c.parentModulus
  modulusImage := c.modulusImage
  inverseImage := c.inverseImage
  authority := clippedAuthority c
  permissions := clipped_permissions c
  imageRights r p hp := ⟨(c.imageRights r p hp).1, (c.imageRights r p hp).2, ⟨r, hp⟩⟩
  codeReadOnly p exec write := by
    obtain ⟨r, code⟩ := exec.2
    rcases write.2 with frame | output
    · exact c.stackImages r p ⟨owned_in_stack _ c.stackValid frame, code⟩
    · exact c.outputImages r p ⟨output, code⟩
  readInput p hp := ⟨(c.readInput p hp).1, (c.readInput p hp).2, .inl (.inr (.inr (.inr (.inl hp))))⟩
  readConstants p hp := ⟨(c.readConstants p hp).1, (c.readConstants p hp).2, .inl (.inr (.inl hp))⟩
  readChildConstants p hp := ⟨(c.readChildConstants p hp).1, (c.readChildConstants p hp).2, .inl (.inr (.inr (.inr (.inr hp))))⟩
  readStack p hp :=
    ⟨(c.readStack p hp).1, (c.readStack p hp).2,
      (stack_partition c hp).elim (fun h => .inr (.inl h)) (fun h => .inl (.inr (.inr (.inl h))))⟩
  writeStack p hp := ⟨(c.writeStack p hp).1, (c.writeStack p hp).2, .inl hp⟩
  writeOutput p hp := ⟨(c.writeOutput p hp).1, (c.writeOutput p hp).2, .inr hp⟩

def AmbientResult {base : Val} (c : AmbientInvocation base) (out : Cpu) : Prop :=
  Result (clipped c) out

def AmbientSamePublic {base : Val} (a b : AmbientInvocation base) : Prop :=
  SamePublic (clipped a) (clipped b)

private theorem run_call {base : Val} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out s t a b, Path (clipped c) s t a b ∧
      LinkedSchedule (family base) c.authority env 0 c.cpu (events (clipped c) s t a b) out ∧
      (events (clipped c) s t a b).length ≤ stepBound ∧ AmbientResult c out ∧
      ∀ e ∈ events (clipped c) s t a b, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨s, t, a, b, path⟩ := native_path (clipped c)
  have image (r : Image) (i : Nat) (inside : i < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
    .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) i inside⟩)
  have owned := path.replay.borrowed_accesses (clipped_permissions c)
  have subset : Crypto.BlsFp6Mul.X86_64.Subset (clipped c).authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have replay := path.replay.sign_bit_weaken subset
  obtain ⟨_, executed, same⟩ := replay.sign_bit_scheduled_owned env owned image 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  change LinkedSchedule (family base) c.authority env 0 {c.cpu with mem := c.cpu.mem}
    (events (clipped c) s t a b) _ at executed
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at executed
  have result := transport path.result path.replay.keeps_platform
    (fun p outside => path.replay.keeps_unwritable p (fun writes => outside ((clipped_permissions c).write p writes))) same
  exact ⟨_, s, t, a, b, path, executed, path.length_le, result, owned⟩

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

namespace bls_fp2_sign_bit

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, s, t, a, b, _, executed, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, executed, bound, result, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, s, t, l, r, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, u, v, x, y, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace (a := clipped a) (b := clipped b) same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sign_bit
end Crypto.BlsFp2SignBit.X86_64.StandardCall
