import Proofs.BlsFp12CyclotomicPow.X86Equal
import Proofs.BlsFp12CyclotomicSquareStandard.X86Ambient
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000
set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64.Ambient
variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Mul.X86_64 (Subset restrict restricted restriction_subset permits_weaken)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul (element toFp12 isCanonical)

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  placed : Placed cpu cpu authority
  wx : ∀ p, authority.executable p → ¬ authority.writable p
  codeValid : ∀ i, (text cpu i).Valid
  constantsValid : ∀ i, (constantRegion cpu i).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  baseValid : (baseRegion cpu).Valid
  resultValid : (resultRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  stackCode : ∀ i, (stack cpu).Disjoint (text cpu i)
  stackConstants : ∀ i, (stack cpu).Disjoint (constantRegion cpu i)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackBase : (stack cpu).Disjoint (baseRegion cpu)
  stackResult : (stack cpu).Disjoint (resultRegion cpu)
  stackExponent : (stack cpu).Disjoint (exponentRegion cpu)
  resultCode : ∀ i, (resultRegion cpu).Disjoint (text cpu i)
  resultConstants : ∀ i, (resultRegion cpu).Disjoint (constantRegion cpu i)
  resultLink : (resultRegion cpu).Disjoint (link cpu)
  resultExponent : (resultRegion cpu).Disjoint (exponentRegion cpu)
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultBase : (resultRegion cpu).Disjoint (baseRegion cpu)
  readBase : Read (baseRegion cpu) authority
  readResult : Read (resultRegion cpu) authority
  readExponent : Read (exponentRegion cpu) authority
  readStack : Read (stack cpu) authority
  readLink : Read (link cpu) authority
  readConstants : ∀ i, Read (constantRegion cpu i) authority
  writeStack : Write (stack cpu) authority
  writeResult : Write (resultRegion cpu) authority
  stackAvailable : 3560 ≤ (cpu.regs.get .rsp).toNat
  squareTargets : ∀ stage ∈ BlsFp12CyclotomicSquareStandard.X86_64.stages,
    canonical (BlsFp12CyclotomicSquareStandard.X86_64.callee stage.1 (squareAnchor cpu).rip) = true
  squareLinks : ∀ stage ∈ BlsFp12CyclotomicSquareStandard.X86_64.stages,
    canonical (BlsFp12CyclotomicSquareStandard.X86_64.resume stage.2 (squareAnchor cpu).rip) = true
  multiplyTargets : ∀ stage ∈ BlsFp12MulStandard.X86_64.stages,
    canonical (BlsFp12MulStandard.X86_64.callee stage.1 (multiplyAnchor cpu).rip) = true
  multiplyLinks : ∀ stage ∈ BlsFp12MulStandard.X86_64.stages,
    canonical (BlsFp12MulStandard.X86_64.resume stage.2 (multiplyAnchor cpu).rip) = true
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (cpu.mem.readSize .q (link cpu).base) = true
  baseAligned : (baseRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  baseCanonical : isCanonical (byteView cpu.mem) (baseRegion cpu).base
  subgroup : ValidBase (toFp12 (element (byteView cpu.mem) (baseRegion cpu).base))
  identity : (BlsFpNeg.ARM64.readWords (byteView cpu.mem) (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, ∀ op, BlsFpMul.X86_64.readLimbs cpu.mem
    (constantRegion cpu (if square then .squarePool op else .multiplyPool op)).base = BlsFpNeg.modulusWords
  localMatch : ∀ op, BlsFpMul.X86_64.readLimbs cpu.mem (constantRegion cpu (.localPool op)).base = BlsFpNeg.modulusWords
  localAligned : ∀ op, (constantRegion cpu (.localPool op)).base.toNat % 8 = 0
  inverse : ∀ square : Bool,
    cpu.mem.readSize .q ((constantRegion cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse


private def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu
    authority := restrict c.authority (parameters c.cpu)
    pc := c.pc
    live := c.live
    placed := ⟨c.placed.image,?_⟩
    permissions := restricted _ _
    wx := fun p x w => c.wx p x.1 w.1
    codeValid := c.codeValid
    constantsValid := c.constantsValid
    stackValid := c.stackValid
    linkValid := c.linkValid
    baseValid := c.baseValid
    resultValid := c.resultValid
    exponentValid := c.exponentValid
    stackCode := c.stackCode
    stackConstants := c.stackConstants
    stackLink := c.stackLink
    stackBase := c.stackBase
    stackResult := c.stackResult
    stackExponent := c.stackExponent
    resultCode := c.resultCode
    resultConstants := c.resultConstants
    resultLink := c.resultLink
    resultExponent := c.resultExponent
    exponentAligned := c.exponentAligned
    resultBase := c.resultBase
    readBase := read_restricted (c.readBase ) (fun p h => .inl (.inr (.inr (.inr (.inl h)))))
    readResult := read_restricted (c.readResult ) (fun p h => .inr (.inl h))
    readExponent := read_restricted (c.readExponent ) (fun p h => .inl (.inr (.inr (.inr (.inr h)))))
    readStack := read_restricted (c.readStack ) (fun p h => .inr (.inr h))
    readLink := read_restricted (c.readLink ) (fun p h => .inl (.inr (.inr (.inl h))))
    readConstants := fun i => read_restricted (c.readConstants i ) (fun p h => .inl (.inr (.inl ⟨i,h⟩)))
    writeStack := write_restricted (c.writeStack ) (fun p h => .inr h)
    writeResult := write_restricted (c.writeResult ) (fun p h => .inl h)
    stackAvailable := c.stackAvailable
    squareTargets := c.squareTargets
    squareLinks := c.squareLinks
    multiplyTargets := c.multiplyTargets
    multiplyLinks := c.multiplyLinks
    stackAligned := c.stackAligned
    returnCanonical := c.returnCanonical
    baseAligned := c.baseAligned
    resultAligned := c.resultAligned
    baseCanonical := c.baseCanonical
    subgroup := c.subgroup
    identity := c.identity
    modulus := c.modulus
    localMatch := c.localMatch
    localAligned := c.localAligned
    inverse := c.inverse

  }
  intro i
  refine ⟨?_,fun p x w => c.wx p x.1 w.1⟩
  intro j hj
  have grant := (c.placed.execute i).code j hj
  exact ⟨grant.1,grant.2,.inl (.inl ⟨i,caller_region_contains_offset _ (c.codeValid i) j hj⟩)⟩

theorem scoped_entry {base : Val} (c : Call base) :
    ∃ d : Invocation base, d.cpu = c.cpu ∧ Subset d.authority c.authority :=
  ⟨clipped c, rfl, restriction_subset _ _⟩

private theorem compose {a b c : Authority} (h : Subset a b) (j : Subset b c) : Subset a c :=
  ⟨fun p x => j.read p (h.read p x),fun p x => j.write p (h.write p x),fun p x => j.exec p (h.exec p x)⟩

private theorem lift {a b : Authority} (h : Subset a b) {start s t : Cpu} {events : List Event}
    (run : Path start a s events t) : Path start b s events t := by
  induction run with
  | nil => exact .nil _
  | wrapper front tail ih =>
    refine .wrapper ?_ ih
    clear ih tail
    induction front with
    | nil => exact .nil _
    | @step _ _ r _ _ _ live fetched form seen grants _ rest =>
      exact .step (r := r) live fetched form seen (permits_weaken h grants) rest
  | square loc sub path _ ih => exact .square loc (compose sub h) path ih
  | multiply loc sub path _ ih => exact .multiply loc (compose sub h) path ih

private theorem lift_schedule {a b : Authority} (h : Subset a b) {start s t : Cpu} {events : List Event}
    {sc : BorrowScope} {env : Environment sc} {tick : Nat}
    (run : ScheduledPath start a env tick s events t) : ScheduledPath start b env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | wrapper front tail ih =>
    exact .wrapper (BlsFp12CyclotomicSquareStandard.X86_64.Ambient.weaken_schedule h front) ih
  | square loc sub path _ ih => exact .square loc (compose sub h) path ih
  | multiply loc sub path _ ih => exact .multiply loc (compose sub h) path ih

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (parameters c.cpu)

def Scheduled {base : Val} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serial, Path c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(parameters c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

private theorem establish {base : Val} (c : Call base) (env : Environment (parameters c.cpu))
    {out : Cpu} {events : List Event} (path : Path c.cpu (clipped c).authority c.cpu events out)
    (result : NativeResult (clipped c) out) :
    ∃ final, Scheduled c env events final ∧ Result (clipped c) final ∧
      ∀ e ∈ events, CallAccess (parameters c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨_,executed,post,rights⟩ := schedule (clipped c) env path result
  have sub : Subset (clipped c).authority c.authority := restriction_subset _ _
  exact ⟨_, ⟨lift_schedule sub executed, _,lift sub path,fun p h => result.frame p
    (fun inside => h (.inr inside)) (fun inside => h (.inl inside))⟩,  post, rights⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun c => Environment (parameters c.cpu)
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result (clipped c)
  stepBound := fun _ => traceBound
  scheduled := fun {_base} c env events out => Scheduled c env events out
  costed := fun {_base} c env _ events out cost =>
    Scheduled c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨_, _, events, path, _, native, _, count⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, executed, result, rights⟩ := establish c env path native
  exact ⟨out, events, executed, count, result, fun e member x atEvent =>
    List.mem_singleton.mp atEvent ▸ rights e member⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨_, _, events, pa, pb, ra, rb, _⟩ := paired (clipped a) (clipped b) same
  obtain ⟨outA, sa, _, _⟩ := establish a envA pa ra
  obtain ⟨outB, sb, _, _⟩ := establish b envB pb rb
  exact ⟨outA, outB, events, events.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_fp12_cyclotomic_pow

def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩
omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_fp12_cyclotomic_pow
end Crypto.BlsFp12CyclotomicPow.X86_64.Ambient

namespace Crypto.BlsFp12CyclotomicPow.X86_64.ADX.Ambient.bls_fp12_cyclotomic_pow

open Crypto.Baseline

def requirements : Stateless.Requirements :=
  @Crypto.BlsFp12CyclotomicPow.X86_64.Ambient.bls_fp12_cyclotomic_pow.profileRequirements ⟨true⟩

theorem equal : Stateless.Equal requirements :=
  @Crypto.BlsFp12CyclotomicPow.X86_64.Ambient.bls_fp12_cyclotomic_pow.profileEqual ⟨true⟩

#print axioms equal

end Crypto.BlsFp12CyclotomicPow.X86_64.ADX.Ambient.bls_fp12_cyclotomic_pow
