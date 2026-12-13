import Proofs.BlsG2Affine.X86Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution loaded)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)

structure Caller (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  codeLoaded : ∀ i : Image, loaded i.bytes (i.address cpu) cpu
  codeRights : ∀ (i : Image) (j : Nat), j < Crypto.Keccak256.byteLength i.bytes →
    canonical (i.address cpu + BitVec.ofNat 64 j) = true ∧ authority.executable (i.address cpu + BitVec.ofNat 64 j)
  codeValid : ∀ i : Image, (i.region cpu).Valid
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (layout cpu).inputBase.toNat % 8 = 0
  outputAligned : (layout cpu).outputBase.toNat % 8 = 0
  inputValid : (inputArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  incomingValid : (incoming cpu).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea accelerated (inverseBase cpu)).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool accelerated (inverseBase cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool accelerated (inverseBase cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool accelerated (inverseBase cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool accelerated (inverseBase cpu)).base = modulusWords
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).base.toNat % 8 = 0
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  readInput : Read (inputArea cpu) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  writeOutput : Write (outputArea cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ authority.readable p
  multiplyPoolValid : ∀ op, (multiplyPool cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (multiplyPool cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((multiplyPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (squarePool cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (squarePool cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((squarePool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea accelerated (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea accelerated (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool accelerated (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  reduced : ∀ i : Fin 3, Crypto.BlsFp6Mul.reduced (read (layout cpu) cpu.mem (.input i))

def callAuthority {base : Val} (c : Caller base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ i : Image, (i.region c.cpu).Contains p⟩

private def clip {base : Val} (c : Caller base) : Invocation base := by
  have separate (p : Val) (x : (callAuthority c).executable p) (w : (callAuthority c).writable p) : False :=
    c.separated p w.2 (.inl x.2)
  refine {
    cpu := c.cpu
    authority := callAuthority c
    pc := c.pc
    live := c.live
    codeLoaded := c.codeLoaded
    codeRights := fun i => ⟨?_, separate⟩
    codeValid := c.codeValid
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
    wx := separate
    stackAvailable := c.stackAvailable
    stackAligned := c.stackAligned
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    inputValid := c.inputValid
    outputValid := c.outputValid
    incomingValid := c.incomingValid
    poolValid := c.poolValid
    exponentValid := c.exponentValid
    oneValid := c.oneValid
    poolAligned := c.poolAligned
    exponentAligned := c.exponentAligned
    inputOutput := c.inputOutput
    inputStack := c.inputStack
    outputStack := c.outputStack
    separated := c.separated
    canonicalTarget := c.canonicalTarget
    canonicalLink := c.canonicalLink
    returnCanonical := c.returnCanonical
    readInput := fun p h => ⟨(c.readInput p h).1, (c.readInput p h).2, .inl (.inr (.inr (.inr h)))⟩
    readStack := fun p h => ⟨(c.readStack p h).1, (c.readStack p h).2, .inr (.inr h)⟩
    writeStack := fun p h => ⟨(c.writeStack p h).1, (c.writeStack p h).2, .inr h⟩
    writeOutput := fun p h => ⟨(c.writeOutput p h).1, (c.writeOutput p h).2, .inl h⟩
    readIncoming := fun p h => ⟨(c.readIncoming p h).1, (c.readIncoming p h).2, .inl (.inr (.inr (.inl h)))⟩
    readConstants := fun p h => ⟨(c.readConstants p h).1, (c.readConstants p h).2, .inl (.inr (.inl h))⟩
    inverseAddValid := c.inverseAddValid
    inverseNegateValid := c.inverseNegateValid
    inverseAddMatch := c.inverseAddMatch
    inverseNegateMatch := c.inverseNegateMatch
    multiplyPoolValid := c.multiplyPoolValid
    multiplyModulus := c.multiplyModulus
    multiplyInverse := c.multiplyInverse
    squarePoolValid := c.squarePoolValid
    squareModulus := c.squareModulus
    squareInverse := c.squareInverse
    exponentMatch := c.exponentMatch
    oneMatch := c.oneMatch
    poolMatch := c.poolMatch
    inverseMatch := c.inverseMatch
    reduced := c.reduced }
  intro j fits
  exact ⟨(c.codeRights i j fits).1, (c.codeRights i j fits).2,
    i, caller_region_contains_offset _ (c.codeValid i) j fits⟩

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (scope c.cpu)

private theorem caller_accesses {base : Val} {c : Caller base} {s : Cpu} {op : Instr}
    {data : List DataAccess} (grant : PermittedAccesses (callAuthority c) s op data) :
    PermittedAccesses c.authority s op data := by
  refine ⟨fun p fetch => ⟨(grant.1 p fetch).1, (grant.1 p fetch).2.1⟩, ?_⟩
  intro a found p bytes
  obtain ⟨address, allowed⟩ := grant.2 a found p bytes
  refine ⟨address, ?_⟩
  cases write : a.write <;> simp only [write, Bool.false_eq_true, if_false, if_true] at allowed ⊢
  all_goals exact allowed.1

private theorem restore_path {base : Val} (c : Caller base) {s out : Cpu} {events : List Event}
    (run : Path c.cpu (callAuthority c) s events out) : Path c.cpu c.authority s events out := by
  have localSegment {s t : Cpu} {ops trace} (walk : Replay decoder x86Instructions c.cpu.rip
      (callAuthority c) s ops trace t) : Replay decoder x86Instructions c.cpu.rip c.authority s ops trace t := by
    induction walk with
    | nil => exact .nil _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (caller_accesses grants) rest
  have fieldSegment {ImageId : Type} {family : Crypto.X86_64.Linked.Family ImageId}
      {s t : Cpu} {trace} (walk : LinkedReplay family (callAuthority c) s trace t) :
      LinkedReplay family c.authority s trace t := by
    induction walk with
    | nil => exact .nil _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (caller_accesses grants) rest
  induction run with
  | nil => exact .nil _
  | localSegment first _ rest => exact .localSegment (localSegment first) rest
  | call site off live fetch pc target grants _ rest => exact .call site off live fetch pc target (caller_accesses grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (fieldSegment first) rest
  | square atPC first _ rest => exact .square atPC (fieldSegment first) rest
  | inverse first _ rest => exact .inverse (fieldSegment first) rest

private theorem restore_schedule {base : Val} (c : Caller base) (env : c.Environment)
    {tick : Nat} {s out : Cpu} {events : List Event}
    (run : ScheduledPath c.cpu (callAuthority c) env tick s events out) :
    ScheduledPath c.cpu c.authority env tick s events out := by
  have localSegment {tick : Nat} {s t : Cpu} {trace} (walk : ScheduledExecution decoder x86Instructions c.cpu.rip
      (callAuthority c) env tick s trace t) : ScheduledExecution decoder x86Instructions c.cpu.rip c.authority env tick s trace t := by
    induction walk with
    | nil => exact .nil _ _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (caller_accesses grants) rest
  have fieldSegment {ImageId : Type} {family : Crypto.X86_64.Linked.Family ImageId}
      {tick : Nat} {s t : Cpu} {trace} (walk : LinkedSchedule family (callAuthority c) env tick s trace t) :
      LinkedSchedule family c.authority env tick s trace t := by
    induction walk with
    | nil => exact .nil _ _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (caller_accesses grants) rest
  induction run with
  | nil => exact .nil _ _
  | localSegment first _ rest => exact .localSegment (localSegment first) rest
  | call site off live fetch pc target grants _ rest => exact .call site off live fetch pc target (caller_accesses grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (fieldSegment first) rest
  | square atPC first _ rest => exact .square atPC (fieldSegment first) rest
  | inverse first _ rest => exact .inverse (fieldSegment first) rest

structure Result {base : Val} (c : Caller base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputPoint c.cpu)
  canonical : Crypto.BlsFp6Mul.reduced (outputValue c.cpu out).1 ∧
    Crypto.BlsFp6Mul.reduced (outputValue c.cpu out).2
  decoded : (Crypto.BlsFp6Mul.toFp2 (outputValue c.cpu out).1,
    Crypto.BlsFp6Mul.toFp2 (outputValue c.cpu out).2) = (decode (inputPoint c.cpu)).toAffine
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

def Scheduled {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serial, Path c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
        serial.mem.read p = c.cpu.mem.read p

private theorem output_agreement {base : Val} (c : Invocation base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope c.cpu) s.mem.read m.read) :
    outputValue c.cpu {s with mem := m} = outputValue c.cpu s := by
  have part (i : Fin 2) :
      read (layout c.cpu) m (.output i) = read (layout c.cpu) s.mem (.output i) := by
    apply read_agree (s := s) (t := {s with mem := m}) (valid_layout c)
    intro p permitted
    have writable : (Operand.output i).buffer ≠ .input := by intro impossible; cases impossible
    exact congrArg (fun value => some (none, value))
      (held p (.inr (output_exclusive c (.output i) writable p permitted)))
  unfold outputValue
  exact congrArg₂ Prod.mk (part 0) (part 1)

theorem realize {base : Val} (c : Caller base) (env : c.Environment)
    {out : Cpu} {events : List Event}
    (path : Path c.cpu (callAuthority c) c.cpu events out) (serial : SerialResult (clip c) out) :
    ∃ actual, Scheduled c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, run, held⟩ := path.scheduled env (clip c).permissions (imageBorrow (clip c)) 0 c.cpu.mem (fun _ _ => rfl)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  have value := (output_agreement (clip c) held).trans serial.value
  exact ⟨_, ⟨restore_schedule c env run, out, restore_path c path, serial.frame⟩,
    ⟨value, value.symm ▸ reference_canonical _, value.symm ▸ reference_decoded _, serial.status, serial.returns, serial.stack,
    serial.saved, serial.platform, fun p h os oo => (held p h).trans (serial.frame p os oo), serial.live⟩,
    path.rights (clip c).permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {_} c => scope c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_g2_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, native, _, value, _⟩ := paired (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, schedule, result, accesses⟩ := realize c env native value
    exact ⟨out, events, schedule, limit, result,
      fun event present access member => (List.mem_singleton.mp member).symm ▸ accesses event present⟩
  · intro base c d envC envD same profile
    obtain ⟨_, _, events, _, nativeC, nativeD, valueC, valueD⟩ := paired (clip c) (clip d) same
    obtain ⟨outC, scheduleC, _, _⟩ := realize c envC nativeC valueC
    obtain ⟨outD, scheduleD, _, _⟩ := realize d envD nativeD valueD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨scheduleC, rfl⟩, ⟨scheduleD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_g2_affine
namespace Baseline.bls_g2_affine
def requirements : Stateless.Requirements := @X86_64.bls_g2_affine.requirements ⟨false⟩
omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_g2_affine.equal ⟨false⟩
end Baseline.bls_g2_affine

namespace Accelerated.bls_g2_affine
def requirements : Stateless.Requirements := @X86_64.bls_g2_affine.requirements ⟨true⟩
omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_g2_affine.equal ⟨true⟩
end Accelerated.bls_g2_affine

end Crypto.BlsG2Affine.X86_64
