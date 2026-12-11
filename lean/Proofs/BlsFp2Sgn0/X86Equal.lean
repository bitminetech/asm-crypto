import Proofs.BlsFp2Sgn0.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sgn0.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative regionSlice_inside)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)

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
  constantsValid : (constantPool base).Valid
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantAlign : (constantPool base).base.toNat % 8 = 0
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackConstants : (wideStack cpu).Disjoint (constantPool base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputConstants : (outputRegion cpu).Disjoint (constantPool base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantPool base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  lowCanonical : (readLimbs cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readLimbs cpu.mem (coefficient cpu true).base).value < modulus
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def AmbientInvocation.Environment {base : Val} (c : AmbientInvocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu)

private def clippedAuthority {base : Val} (c : AmbientInvocation base) : Authority where
  readable p := c.authority.readable p ∧ (scope base c.cpu).protected p
  writable p := c.authority.writable p ∧ (scope base c.cpu).exclusive p
  executable p := c.authority.executable p ∧ ∃ r, (imageRegion base r).Contains p

private def clipped {base : Val} (c : AmbientInvocation base) : Invocation base where
  cpu := c.cpu
  authority := clippedAuthority c
  pc := c.pc
  live := c.live
  images := c.images
  imageValid := c.imageValid
  stackValid := c.stackValid
  inputValid := c.inputValid
  outputValid := c.outputValid
  constantsValid := c.constantsValid
  stackAlign := c.stackAlign
  inputAlign := c.inputAlign
  outputAlign := c.outputAlign
  constantAlign := c.constantAlign
  stackInput := c.stackInput
  stackOutput := c.stackOutput
  stackConstants := c.stackConstants
  stackImages := c.stackImages
  outputImages := c.outputImages
  outputInput := c.outputInput
  outputConstants := c.outputConstants
  returnCanonical := c.returnCanonical
  lowCanonical := c.lowCanonical
  highCanonical := c.highCanonical
  modulusImage := c.modulusImage
  inverseImage := c.inverseImage
  imageRights := fun r p h => ⟨(c.imageRights r p h).1, (c.imageRights r p h).2, ⟨r, h⟩⟩
  codeReadOnly p exec write := by
    obtain ⟨r, code⟩ := exec.2
    rcases write.2 with frame | output
    · have inside := regionSlice_inside (wideStack c.cpu) 0 280 c.stackValid
        (by change 0 + 280 ≤ 288; decide) p frame
      exact c.stackImages r p ⟨inside, code⟩
    · exact c.outputImages r p ⟨output, code⟩
  readInput := fun p h => ⟨(c.readInput p h).1, (c.readInput p h).2, .inl (.inr (.inr (.inr h)))⟩
  readConstants := fun p h => ⟨(c.readConstants p h).1, (c.readConstants p h).2, .inl (.inr (.inl h))⟩
  readStack := by
    intro p h
    have raw := c.readStack p h
    refine ⟨raw.1, raw.2, ?_⟩
    by_cases linkage : (linkRegion c.cpu).Contains p
    · exact .inl (.inr (.inr (.inl linkage)))
    · apply Or.inr ∘ Or.inl
      let q := (wideStack c.cpu).base
      have range : q.toNat + 288 ≤ 2 ^ 64 := c.stackValid
      have initial : q.toNat ≤ p.toNat := h.1
      have last : p.toNat < q.toNat + 288 := h.2
      have linkBase : (q + 280#64).toNat = q.toNat + 280 := by
        rw [BitVec.toNat_add, show (280#64).toNat = 280 from rfl, Nat.mod_eq_of_lt (by omega)]
      change ¬((q + 280#64).toNat ≤ p.toNat ∧ p.toNat < (q + 280#64).toNat + 8) at linkage
      rw [linkBase] at linkage
      change (q + 0#64).toNat ≤ p.toNat ∧ p.toNat < (q + 0#64).toNat + 280
      rw [BitVec.add_zero]
      omega
  writeStack := fun p h => ⟨(c.writeStack p h).1, (c.writeStack p h).2, .inl h⟩
  writeOutput := fun p h => ⟨(c.writeOutput p h).1, (c.writeOutput p h).2, .inr h⟩
  permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

private theorem scheduled_authority {base : Val} {c : AmbientInvocation base} (env : c.Environment)
    {tick : Nat} {s t : Cpu} {seen : List Event}
    (run : LinkedSchedule (family base) (clipped c).authority env tick s seen t) :
    LinkedSchedule (family base) c.authority env tick s seen t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨fun p h => ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩, ?_⟩ ih
    intro a seen p inside
    obtain ⟨address, rights⟩ := grants.2 a seen p inside
    refine ⟨address, ?_⟩
    cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at rights ⊢
    all_goals exact rights.1

structure Result {base : Val} (c : AmbientInvocation base) (out : Cpu) : Prop where
  word : out.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  sp : stack out = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem transport {base : Val} {c : AmbientInvocation base} {serial : Cpu} {other : Mem}
    (ret : TailResult (clipped c) serial) (platform : platformState serial = platformState c.cpu)
    (outside : ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p)
    (same : KeepsBorrowed (scope base c.cpu) serial.mem.read other.read) :
    Result c {serial with mem := other} := by
  refine ⟨?_, ret.statusCode, ret.link, ret.sp, ret.live, ret.saved, platform, ?_⟩
  · have word : other.readSize .q (outputRegion c.cpu).base = serial.mem.readSize .q (outputRegion c.cpu).base := by
      apply Mem.readN_congr _ _ _ 8
      intro i fits
      exact same _ (.inr (.inr (caller_region_contains_offset _ c.outputValid i fits)))
    exact word.trans ret.word
  · intro p inside exterior
    exact (same p inside).trans (outside p exterior)

private theorem run_call {base : Val} (c : AmbientInvocation base) (env : c.Environment) :
    ∃ out s t a b, Path (clipped c) s t a b ∧
      LinkedSchedule (family base) c.authority env 0 c.cpu (events (clipped c) s t a b) out ∧
      (events (clipped c) s t a b).length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events (clipped c) s t a b, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨s, t, a, b, path⟩ := native_path (clipped c)
  have image (r : Image) (i : Nat) (inside : i < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
    .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) i inside⟩)
  obtain ⟨_, executed, same⟩ := path.replay.scheduled env (clipped c).permissions image 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule (family base) (clipped c).authority env 0
    {c.cpu with mem := c.cpu.mem} _ _ at executed
  rw [initial] at executed
  have result := transport path.result path.replay.keeps_platform
    (fun p outside => path.replay.keeps_unwritable p (fun writes => outside ((clipped c).permissions.write p writes))) same
  exact ⟨_, s, t, a, b, path, scheduled_authority env executed, path.length_le, result, path.replay.borrowed_accesses (clipped c).permissions⟩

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
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (family base) c.authority env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => SamePublic (clipped a) (clipped b)

namespace bls_fp2_sgn0

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, s, t, a, b, _, executed, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, executed, bound, result, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, s, t, l, r, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, u, v, x, y, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sgn0
end Crypto.BlsFp2Sgn0.X86_64
