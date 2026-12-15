import Proofs.BlsFp12Inverse.X86Equal

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12Inverse.X86_64.Ambient

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.Keccak256 (byteLength)

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  codeLoaded : ∀ i : Image, loaded i.bytes (i.address cpu) cpu
  executeCode : ∀ i : Image, ∀ j < byteLength i.bytes,
    canonical (i.address cpu + BitVec.ofNat 64 j) = true ∧ authority.executable (i.address cpu + BitVec.ofNat 64 j)
  codeValid : ∀ i : Image, (i.region cpu).Valid
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : ((layout cpu).base .input).toNat % 8 = 0
  outputAligned : ((layout cpu).base .result).toNat % 8 = 0
  inputValid : (inputArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  incomingValid : (incoming cpu).Valid
  addValid : (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  negValid : (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base.toNat % 8 = 0
  arithmeticValid : ∀ inv op, (arithmeticPool cpu inv op).Valid
  arithmeticMatch : ∀ inv op, readLimbs cpu.mem (arithmeticPool cpu inv op).base = modulusWords
  arithmeticInverse : ∀ inv, cpu.mem.readSize .q ((arithmeticPool cpu inv .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localExtent : ∀ op, (localPool cpu op).Valid
  localAligned : ∀ op, (localPool cpu op).base.toNat % 8 = 0
  localMatch : ∀ op, readLimbs cpu.mem (localPool cpu op).base = modulusWords
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  readInput : BlsFp12Inverse.X86_64.Read (inputArea cpu) authority
  readStack : BlsFp12Inverse.X86_64.Read (frame cpu) authority
  writeStack : BlsFp12Inverse.X86_64.Write (frame cpu) authority
  readOutput : BlsFp12Inverse.X86_64.Read (outputArea cpu) authority
  writeOutput : BlsFp12Inverse.X86_64.Write (outputArea cpu) authority
  readIncoming : BlsFp12Inverse.X86_64.Read (incoming cpu) authority
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ authority.readable p
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base = modulusWords
  negMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base = modulusWords
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalInput : ∀ i : Fin 2, (coefficients (layout cpu) (byteView cpu.mem) .input i).canonical

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (scope c.cpu)

structure Result {base : Val} (c : Call base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ i : Image, (i.region c.cpu).Contains p⟩

private theorem disjoint {base : Val} (c : Call base) (p : Val) :
    (clippedAuthority c).executable p → ¬(clippedAuthority c).writable p :=
  fun h w => c.separated p w.2 (.inl h.2)

private def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu
    pc := c.pc
    live := c.live
    codeLoaded := c.codeLoaded
    codeValid := c.codeValid
    stackAvailable := c.stackAvailable
    stackAligned := c.stackAligned
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    inputValid := c.inputValid
    outputValid := c.outputValid
    incomingValid := c.incomingValid
    addValid := c.addValid
    negValid := c.negValid
    poolValid := c.poolValid
    exponentValid := c.exponentValid
    oneValid := c.oneValid
    poolAligned := c.poolAligned
    exponentAligned := c.exponentAligned
    arithmeticValid := c.arithmeticValid
    arithmeticMatch := c.arithmeticMatch
    arithmeticInverse := c.arithmeticInverse
    inputOutput := c.inputOutput
    inputStack := c.inputStack
    outputStack := c.outputStack
    separated := c.separated
    canonicalTarget := c.canonicalTarget
    canonicalLink := c.canonicalLink
    returnCanonical := c.returnCanonical
    readInput := ?_
    readStack := ?_
    writeStack := ?_
    readOutput := ?_
    writeOutput := ?_
    readIncoming := ?_
    readConstants := ?_
    exponentMatch := c.exponentMatch
    oneMatch := c.oneMatch
    addMatch := c.addMatch
    negMatch := c.negMatch
    poolMatch := c.poolMatch
    inverseMatch := c.inverseMatch
    canonicalInput := c.canonicalInput
    localExtent := c.localExtent
    localAligned := c.localAligned
    localMatch := c.localMatch
    authority := clippedAuthority c
    codeRights := ?_
    wx := disjoint c
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩ }
  · intro i
    refine ⟨?_, disjoint c⟩
    intro j fits
    exact ⟨(c.executeCode i j fits).1, (c.executeCode i j fits).2, i,
      caller_region_contains_offset _ (c.codeValid i) j fits⟩
  · exact fun p h => ⟨(c.readInput p h).1, (c.readInput p h).2, .inl (.inr (.inr (.inr h)))⟩
  · exact fun p h => ⟨(c.readStack p h).1, (c.readStack p h).2, .inr (.inr h)⟩
  · exact fun p h => ⟨(c.writeStack p h).1, (c.writeStack p h).2, .inr h⟩
  · exact fun p h => ⟨(c.readOutput p h).1, (c.readOutput p h).2, .inr (.inl h)⟩
  · exact fun p h => ⟨(c.writeOutput p h).1, (c.writeOutput p h).2, .inl h⟩
  · exact fun p h => ⟨(c.readIncoming p h).1, (c.readIncoming p h).2, .inl (.inr (.inr (.inl h)))⟩
  · exact fun p h => ⟨(c.readConstants p h).1, (c.readConstants p h).2, .inl (.inr (.inl h))⟩


private theorem sub {base : Val} (c : Call base) : Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem scoped_entry {base : Val} (c : Call base) :
    ∃ d : Invocation base, d.cpu = c.cpu ∧ Subset d.authority c.authority :=
  ⟨clipped c, rfl, sub c⟩

theorem weaken_schedule {Kind : Type} {image : Family Kind} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : LinkedSchedule image a env tick s trace t) :
    LinkedSchedule image b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih


private theorem weaken_local {decoder bytes base} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : ScheduledExecution decoder bytes base a env tick s trace t) :
    ScheduledExecution decoder bytes base b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

open Crypto.BlsFp6Inverse.X86_64 (weaken_replay)

private theorem neg_serial {start s t : Cpu} {a b : Authority} {trace : List Event}
    (rights : Subset a b) (run : BlsFp6NegStandard.X86_64.Path start a s trace t) :
    BlsFp6NegStandard.X86_64.Path start b s trace t := by
  induction run with
  | nil => exact .nil _
  | call site live fetch pos target grants _ ih =>
    exact .call site live fetch pos target (permits_weaken rights grants) ih
  | segment i p _ ih => exact .segment i (field_weaken rights p) ih

private theorem lift_serial {start s t : Cpu} {a b : Authority} {trace : List Event}
    (rights : Subset a b) (run : Path start a s trace t) :
    Path start b s trace t := by
  induction run with
  | nil => exact .nil _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (field_weaken rights p) ih
  | multiply pc p _ ih => exact .multiply pc (Product.weaken rights p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_replay rights p) ih
  | rotate pc p _ ih => exact .rotate pc (weaken_replay rights p) ih
  | negate pc p _ ih => exact .negate pc (neg_serial rights p) ih
  | inverse pc p _ ih => exact .inverse pc (fp6_inverse_weaken rights p) ih

private theorem neg_scheduled {start s t : Cpu} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {trace : List Event}
    (rights : Subset a b) (run : BlsFp6NegStandard.X86_64.ScheduledPath start a env tick s trace t) :
    BlsFp6NegStandard.X86_64.ScheduledPath start b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | call site live fetch pos target grants _ ih =>
    exact .call site live fetch pos target (permits_weaken rights grants) ih
  | segment i p _ ih => exact .segment i (weaken_local rights p) ih

private theorem inv_scheduled {start s t : Cpu} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {trace : List Event}
    (rights : Subset a b) (run : BlsFp6Inverse.X86_64.ScheduledPath start a env tick s trace t) :
    BlsFp6Inverse.X86_64.ScheduledPath start b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (weaken_local rights p) ih
  | multiply pc p _ ih => exact .multiply pc (weaken_schedule rights p) ih
  | add pc p _ ih => exact .add pc (weaken_schedule rights p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_schedule rights p) ih
  | nonresidue pc p _ ih => exact .nonresidue pc (weaken_schedule rights p) ih
  | square pc p _ ih => exact .square pc (weaken_schedule rights p) ih
  | inverse p _ ih => exact .inverse (weaken_schedule rights p) ih

private theorem mul_scheduled {start s t : Cpu} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {trace : List Event}
    (rights : Subset a b) (run : BlsFp6MulStandard.X86_64.ScheduledPath start a env tick s trace t) :
    BlsFp6MulStandard.X86_64.ScheduledPath start b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (weaken_local rights p) ih
  | multiply pc p _ ih => exact .multiply pc (weaken_schedule rights p) ih
  | add pc p _ ih => exact .add pc (weaken_schedule rights p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_schedule rights p) ih
  | nonresidue pc p _ ih => exact .nonresidue pc (weaken_schedule rights p) ih

private theorem lift_scheduled {start s t : Cpu} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {trace : List Event}
    (rights : Subset a b) (run : ScheduledPath start a env tick s trace t) :
    ScheduledPath start b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (weaken_local rights p) ih
  | multiply pc p _ ih => exact .multiply pc (mul_scheduled rights p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_schedule rights p) ih
  | rotate pc p _ ih => exact .rotate pc (weaken_schedule rights p) ih
  | negate pc p _ ih => exact .negate pc (neg_scheduled rights p) ih
  | inverse pc p _ ih => exact .inverse pc (inv_scheduled rights p) ih

def Scheduled {base : Val} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serial, Path c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

private theorem establish {base : Val} (c : Call base) (env : c.Environment)
    {out : Cpu} {events : List Event}
    (path : Path c.cpu (clipped c).authority c.cpu events out) (serial : SerialResult (clipped c) out) :
    ∃ actual, Scheduled c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨actual, run, value, rights⟩ := realize (clipped c) env path serial
  exact ⟨actual, ⟨lift_scheduled (sub c) run, out, lift_serial (sub c) path,
    fun p away => serial.frame p (fun h => away (.inr h)) (fun h => away (.inl h))⟩,
    ⟨value.value, value.status, value.returns, value.stack, value.saved, value.platform,
     value.frame, value.live⟩, rights⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {_} c => scope c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => Scheduled c env events out
  costed := fun {base} c env _ events out cost =>
    Scheduled c env events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_fp12_inverse

def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, native, _, value, _⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, schedule, result, accesses⟩ := establish c env native value
    exact ⟨out, events, schedule, limit, result,
      fun event present access member => (List.mem_singleton.mp member).symm ▸ accesses event present⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, nativeC, nativeD, valueC, valueD⟩ := paired (clipped c) (clipped d) same
    obtain ⟨outC, scheduleC, _, _⟩ := establish c envC nativeC valueC
    obtain ⟨outD, scheduleD, _, _⟩ := establish d envD nativeD valueD
    exact ⟨outC, outD, events, events.length, ⟨scheduleC, rfl⟩, ⟨scheduleD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩
omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_fp12_inverse
end Crypto.BlsFp12Inverse.X86_64.Ambient

namespace Crypto.BlsFp12Inverse.X86_64.ADX.Ambient.bls_fp12_inverse

open Crypto.Baseline

def requirements : Stateless.Requirements :=
  @Crypto.BlsFp12Inverse.X86_64.Ambient.bls_fp12_inverse.profileRequirements ⟨true⟩

theorem equal : Stateless.Equal requirements :=
  @Crypto.BlsFp12Inverse.X86_64.Ambient.bls_fp12_inverse.profileEqual ⟨true⟩

#print axioms equal

end Crypto.BlsFp12Inverse.X86_64.ADX.Ambient.bls_fp12_inverse
