import Proofs.BlsFpSqrt.X86StandardEqual
import Proofs.BlsFpPow.X86StandardNativeMemory
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFpSqrt.X86_64.Standard.Ambient

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

structure Call (fast : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded (imageInstructions fast i) (imageBase fast base i) cpu
  codeExecutable : ∀ i j, j < byteLength (imageInstructions fast i) →
    canonical (imageBase fast base i + BitVec.ofNat 64 j) = true ∧
      authority.executable (imageBase fast base i + BitVec.ofNat 64 j)
  codeValid : ∀ i, (codeArea fast base i).Valid
  canonicalPower : canonical (powerAt fast base) = true
  canonicalMultiply : canonical (multiplyAt fast base) = true
  canonicalAfterPow : canonical (base + 39#64) = true
  canonicalAfterMul : canonical (base + 57#64) = true
  canonicalFailure : canonical (base + 286#64) = true
  canonicalReturn : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 1096 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  input : Readable (inputArea cpu) authority
  returnSlot : Readable (returnArea cpu) authority
  literal : Readable (exponentArea base) authority
  montgomeryOne : Readable (oneArea fast base) authority
  constants : Readable (poolArea fast base) authority
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  outputValid : (outputArea cpu).Valid
  outputWrite : ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  exclusiveShared : ∀ p, (scope fast base cpu).exclusive p → ¬
    ((∃ i, (codeArea fast base i).Contains p) ∨ (exponentArea base).Contains p ∨
      (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p ∨ (returnArea cpu).Contains p)
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  poolAligned : (poolArea fast base).base.toNat % 8 = 0
  inputReduced : inputValue cpu < modulus
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = Crypto.BlsFpSqrt.exponent
  oneMatch : (readLimbs cpu.mem (oneArea fast base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : if fast then Crypto.BlsFpMul.X86_64.ADX.modulusWords cpu (multiplyAt fast base) = modulusWords
    else Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyAt fast base) = modulusWords
  inverseMatch : if fast then Crypto.BlsFpMul.X86_64.ADX.constantWord cpu (multiplyAt fast base) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
    else Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyAt fast base) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse


private def clipAuthority {fast : Bool} {base : Val} (c : Call fast base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope fast base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope fast base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ i, (codeArea fast base i).Contains p⟩

private def clip {fast : Bool} {base : Val} (c : Call fast base) : Invocation fast base := by
  refine {
    cpu := c.cpu
    authority := clipAuthority c
    pc := c.pc
    active := c.active
    loaded := c.loaded
    codeRights := ?_
    codeValid := c.codeValid
    canonicalPower := c.canonicalPower
    canonicalMultiply := c.canonicalMultiply
    canonicalAfterPow := c.canonicalAfterPow
    canonicalAfterMul := c.canonicalAfterMul
    canonicalFailure := c.canonicalFailure
    canonicalReturn := c.canonicalReturn
    stackAvailable := c.stackAvailable
    stackAligned := c.stackAligned
    input := ?_
    returnSlot := ?_
    literal := ?_
    montgomeryOne := ?_
    constants := ?_
    stackRead := ?_
    stackWrite := ?_
    outputValid := c.outputValid
    outputWrite := ?_
    outputInput := c.outputInput
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    exclusiveShared := c.exclusiveShared
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    exponentAligned := c.exponentAligned
    poolAligned := c.poolAligned
    inputReduced := c.inputReduced
    exponentMatch := c.exponentMatch
    oneMatch := c.oneMatch
    poolMatch := c.poolMatch
    inverseMatch := c.inverseMatch

    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩ }
  · intro i
    refine ⟨?_, fun p hx hw => c.exclusiveShared p hw.2 (.inl hx.2)⟩
    intro j hj
    exact ⟨(c.codeExecutable i j hj).1, (c.codeExecutable i j hj).2,
      ⟨i, caller_region_contains_offset _ (c.codeValid i) j hj⟩⟩
  · exact ⟨c.input.1, fun p hit => ⟨(c.input.2 p hit).1, (c.input.2 p hit).2,
      .inl (.inr (.inr (.inr (.inr (.inr hit)))))⟩⟩
  · exact ⟨c.returnSlot.1, fun p hit => ⟨(c.returnSlot.2 p hit).1, (c.returnSlot.2 p hit).2,
      .inl (.inr (.inr (.inr (.inr (.inl hit)))))⟩⟩
  · exact ⟨c.literal.1, fun p hit => ⟨(c.literal.2 p hit).1, (c.literal.2 p hit).2,
      .inl (.inr (.inl hit))⟩⟩
  · exact ⟨c.montgomeryOne.1, fun p hit => ⟨(c.montgomeryOne.2 p hit).1, (c.montgomeryOne.2 p hit).2,
      .inl (.inr (.inr (.inl hit)))⟩⟩
  · exact ⟨c.constants.1, fun p hit => ⟨(c.constants.2 p hit).1, (c.constants.2 p hit).2,
      .inl (.inr (.inr (.inr (.inl hit))))⟩⟩
  · exact fun p hit => ⟨(c.stackRead p hit).1, (c.stackRead p hit).2, .inr (.inl hit)⟩
  · exact fun p hit => ⟨(c.stackWrite p hit).1, (c.stackWrite p hit).2, .inl hit⟩
  · exact fun p hit => ⟨(c.outputWrite p hit).1, (c.outputWrite p hit).2, .inr hit⟩

private theorem clip_subset {fast : Bool} {base : Val} (c : Call fast base) :
    Subset (clip c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

def Call.Environment {fast : Bool} {base : Val} (c : Call fast base) :=
  Crypto.X86_64.Environment (scope fast base c.cpu)

private theorem weaken_power_wrapper {accelerated : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpPow.X86_64.Standard.WrapperSchedule accelerated base a env tick s events t) :
    Crypto.BlsFpPow.X86_64.Standard.WrapperSchedule accelerated base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_baseline {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpMul.X86_64.StandardCall.ScheduledExecution base a env tick s events t) :
    Crypto.BlsFpMul.X86_64.StandardCall.ScheduledExecution base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_adx {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpMul.X86_64.ADX.ScheduledExecution base a env tick s events t) :
    Crypto.BlsFpMul.X86_64.ADX.ScheduledExecution base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_power {accelerated : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpPow.X86_64.Standard.LinkedSchedule accelerated base a env tick s events t) :
    Crypto.BlsFpPow.X86_64.Standard.LinkedSchedule accelerated base b env tick s events t := by
  induction run with
  | done => exact .done _ _
  | wrapper steps _ ih => exact .wrapper (weaken_power_wrapper subset steps) ih
  | baseline profile steps _ ih => exact .baseline profile (weaken_baseline subset steps) ih
  | accelerated profile steps _ ih => exact .accelerated profile (weaken_adx subset steps) ih

private theorem weaken_sqrt_wrapper {fast : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {sc : BorrowScope} {env : Environment sc} {tick : Nat} {events : List Event}
    (subset : Subset a b) (run : WrapperSchedule fast base a env tick s events t) :
    WrapperSchedule fast base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

/-- One exact linked schedule in the complete CPU state, using the caller's authority. -/
inductive FullSchedule {fast : Bool} {base : Val} (c : Call fast base) (env : c.Environment) :
    Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : FullSchedule c env tick s [] s
  | wrapper {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : WrapperSchedule fast base c.authority env tick s front t)
      (rest : FullSchedule c env (tick + front.length) t back out) :
      FullSchedule c env tick s (front ++ back) out
  | power {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpPow.X86_64.Standard.LinkedSchedule fast (powerAt fast base) c.authority env tick s front t)
      (rest : FullSchedule c env (tick + front.length) t back out) :
      FullSchedule c env tick s (front ++ back) out
  | baseline {tick : Nat} {s t out : Cpu} {front back : List Event}
      (profile : fast = false)
      (execute : Crypto.BlsFpMul.X86_64.StandardCall.ScheduledExecution (multiplyAt false base) c.authority env tick s front t)
      (rest : FullSchedule c env (tick + front.length) t back out) :
      FullSchedule c env tick s (front ++ back) out
  | accelerated {tick : Nat} {s t out : Cpu} {front back : List Event}
      (profile : fast = true)
      (execute : Crypto.BlsFpMul.X86_64.ADX.ScheduledExecution (multiplyAt true base) c.authority env tick s front t)
      (rest : FullSchedule c env (tick + front.length) t back out) :
      FullSchedule c env tick s (front ++ back) out

private theorem full_schedule {fast : Bool} {base : Val} {c : Call fast base} {env : c.Environment}
    {s serial : Cpu} {events : List Event} (path : Native (clip c) s events serial) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed (scope fast base c.cpu) s.mem.read m.read) :
    ∃ memory, FullSchedule c env tick {s with mem := m} events {serial with mem := memory} ∧
      KeepsBorrowed (scope fast base c.cpu) serial.mem.read memory.read := by
  induction path generalizing tick m with
  | done => exact ⟨m, .done _ _, same⟩
  | @wrapper s t out front back first _ ih =>
    obtain ⟨middle, began, held⟩ := first.scheduled env (clip c).permissions (code_held (clip c) .sqrt) tick m same
    obtain ⟨final, finish, agreement⟩ := ih (tick + front.length) middle held
    exact ⟨final, .wrapper (weaken_sqrt_wrapper (clip_subset c) began) finish, agreement⟩
  | @power s t out front back first _ ih =>
    have baselineCode : fast = false → ∀ j < byteLength Crypto.BlsFpMul.Standard.x86Instructions,
        (scope fast base c.cpu).protected (Crypto.BlsFpPow.X86_64.Standard.calleeBase false (powerAt fast base) + BitVec.ofNat 64 j) := by
      intro profile
      subst fast
      rw [product_base]
      exact code_held (clip c) .multiply
    have adxCode : fast = true → ∀ j < byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions,
        (scope fast base c.cpu).protected (Crypto.BlsFpPow.X86_64.Standard.calleeBase true (powerAt fast base) + BitVec.ofNat 64 j) := by
      intro profile
      subst fast
      rw [product_base]
      exact code_held (clip c) .multiply
    obtain ⟨middle, began, held⟩ := first.scheduled env (child_authority_parent (clip c))
      (code_held (clip c) .power) baselineCode adxCode tick m same
    obtain ⟨final, finish, agreement⟩ := ih (tick + front.length) middle held
    have subset : Subset (powerAuthority (clip c)) c.authority :=
      ⟨fun _ h => h.1.1, fun _ h => h.1.1, fun _ h => h.1.1⟩
    exact ⟨final, .power (weaken_power subset began) finish, agreement⟩
  | @baseline s t out front back auth profile cap sub first _ ih =>
    have code : ∀ j < byteLength Crypto.BlsFpMul.Standard.x86Instructions,
        (scope fast base c.cpu).protected (multiplyAt false base + BitVec.ofNat 64 j) := by
      subst fast
      exact code_held (clip c) .multiply
    obtain ⟨middle, began, held⟩ := first.scheduled env cap code tick m same
    obtain ⟨final, finish, agreement⟩ := ih (tick + front.length) middle held
    have subset : Subset auth c.authority :=
      ⟨fun p h => (clip_subset c).1 p (sub.1 p h), fun p h => (clip_subset c).write p (sub.write p h),
        fun p h => (clip_subset c).exec p (sub.exec p h)⟩
    exact ⟨final, .baseline profile (weaken_baseline subset began) finish, agreement⟩
  | @accelerated s t out front back auth profile cap sub first _ ih =>
    have code : ∀ j < byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions,
        (scope fast base c.cpu).protected (multiplyAt true base + BitVec.ofNat 64 j) := by
      subst fast
      exact code_held (clip c) .multiply
    obtain ⟨middle, began, held⟩ := first.scheduled env cap code tick m same
    obtain ⟨final, finish, agreement⟩ := ih (tick + front.length) middle held
    have subset : Subset auth c.authority :=
      ⟨fun p h => (clip_subset c).1 p (sub.1 p h), fun p h => (clip_subset c).write p (sub.write p h),
        fun p h => (clip_subset c).exec p (sub.exec p h)⟩
    exact ⟨final, .accelerated profile (weaken_adx subset began) finish, agreement⟩

private theorem baseline_unwritable {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay base a s ops events t)
    (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i ops events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, mem, _⟩ :=
      Crypto.Kzg.FrMul.X86_64.memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have untouched : ¬effect.touches p := by
      intro used
      obtain ⟨access, present, writes, within⟩ := touch p used
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ untouched)

private theorem adx_unwritable {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.ADX.Replay base a s ops events t)
    (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i ops events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, mem, _⟩ :=
      Crypto.BlsFpMul.X86_64.ADX.memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have untouched : ¬effect.touches p := by
      intro used
      obtain ⟨access, present, writes, within⟩ := touch p used
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ untouched)

private theorem serial_frame {fast : Bool} {base : Val} {c : Call fast base}
    {s t : Cpu} {events : List Event} (path : Native (clip c) s events t) :
    ∀ p, ¬(scope fast base c.cpu).exclusive p → t.mem.read p = s.mem.read p := by
  induction path with
  | done => exact fun _ _ => rfl
  | wrapper first _ ih =>
    exact fun p outside => (ih p outside).trans (first.keeps_unwritable p (fun h => outside h.2))
  | power first _ ih =>
    exact fun p outside => (ih p outside).trans
      (first.keeps_unwritable p (fun h => outside ((child_authority_parent (clip c)).write p h)))
  | baseline _ rights _ first _ ih =>
    exact fun p outside => (ih p outside).trans (baseline_unwritable first p (fun h => outside (rights.write p h)))
  | accelerated _ rights _ first _ ih =>
    exact fun p outside => (ih p outside).trans (adx_unwritable first p (fun h => outside (rights.write p h)))

def Scheduled {fast : Bool} {base : Val} (c : Call fast base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  FullSchedule c env 0 c.cpu events out ∧
    ∃ serialOut, Native (clip c) c.cpu events serialOut ∧
      ∀ p, ¬(scope fast base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p

def stackBound : Nat := 1096

structure ObservedResult {fast : Bool} {base : Val} (c : Call fast base) (out : Cpu) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readLimbs out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  code : out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope fast base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem realize {fast : Bool} {base : Val} (c : Call fast base) (env : c.Environment)
    {out : Cpu} {events : List Event} (path : Native (clip c) c.cpu events out) (serial : SerialResult (clip c) out) :
    ∃ actual, Scheduled c env events actual ∧ ObservedResult c actual ∧
      ∀ e ∈ events, CallAccess (scope fast base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨memory, run, held⟩ := full_schedule (env := env) path 0 c.cpu.mem (fun _ _ => rfl)
  have outSame := limbs_kept out.mem memory (outputArea c.cpu) c.outputValid
    (by change 48 ≤ 48; decide) (fun p inside => held p (.inr (.inr inside)))
  refine ⟨_, ⟨run, out, path, serial_frame path⟩, ⟨?_, ?_, serial.code, serial.pc, serial.stack, serial.live, serial.preserved,
    path.platform, fun p inside stack output => (held p inside).trans (serial.frame p stack output)⟩, path.borrowed⟩
  · intro n answer
    change (readLimbs memory (outputArea c.cpu).base).value = n
    rw [outSame]
    exact serial.value n answer
  · intro fail p inside
    exact (held p (.inr (.inr inside))).trans (serial.failure fail p inside)

structure SamePublic {fast : Bool} {base : Val} (c d : Call fast base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)
  status : accepted c.cpu = accepted d.cpu


private theorem paired {fast : Bool} {base : Val} {c d : Call fast base} (shared : SamePublic c d) :
    ∃ s t events, events.length ≤ instructionBound ∧
      Native (clip c) c.cpu events s ∧ Native (clip d) d.cpu events t ∧
      SerialResult (clip c) s ∧ SerialResult (clip d) t :=
  Standard.paired ⟨shared.stack, shared.input, shared.output, shared.link, shared.status⟩

def specification (fast : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call fast
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope fast base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := ObservedResult
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => Scheduled c env events out
  costed := fun {base} c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_sqrt

private theorem base_equal (fast : Bool) : Stateless.Equal (specification fast).requirements := by
  refine (specification fast).equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    have own : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, trace, bound, native, _, facts, _⟩ := paired own
    obtain ⟨out, scheduled, value, permitted⟩ := realize c env native facts
    exact ⟨out, trace, scheduled, bound, value,
      fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ permitted e seen⟩
  · intro base c d envS envT shared _
    obtain ⟨_, _, trace, _, serialS, serialT, valueS, valueT⟩ := paired shared
    obtain ⟨outS, runS, _, _⟩ := realize c envS serialS valueS
    obtain ⟨outT, runT, _, _⟩ := realize d envT serialT valueT
    exact ⟨outS, outT, trace, _, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

def ScheduledFailure (fast : Bool) : Prop :=
  ∀ {base : Val} (c : Call fast base) (env : c.Environment), reference (inputValue c.cpu) = none →
    ∃ out events, Scheduled c env events out ∧ ObservedResult c out ∧ events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p

def requirements (fast : Bool) : Stateless.Requirements :=
  { (specification fast).requirements with referenceAndSafety := (specification fast).Complete ∧ ScheduledFailure fast }

theorem equal (fast : Bool) : Stateless.Equal (requirements fast) := by
  have core := base_equal fast
  refine ⟨⟨core.referenceAndSafety, ?_⟩, core.concurrentExecution,
    core.publicControlAndAddresses, core.permittedDisclosures,
    core.instructionTiming, core.leafAndEffects⟩
  intro base c env no
  have failed : accepted c.cpu = false := by simp [accepted, no]
  obtain ⟨_, events, bound, native, result, footprint⟩ := failed_trace (clip c) failed
  obtain ⟨out, scheduled, value, _⟩ := realize c env native result
  exact ⟨out, events, scheduled, value, bound, footprint⟩
#print axioms equal
end bls_fp_sqrt
end Crypto.BlsFpSqrt.X86_64.Standard.Ambient

namespace Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Baseline.bls_fp_sqrt

def requirements := Ambient.bls_fp_sqrt.requirements false

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Ambient.bls_fp_sqrt.equal false

end Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Baseline.bls_fp_sqrt

namespace Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Accelerated.bls_fp_sqrt

def requirements := Ambient.bls_fp_sqrt.requirements true

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Ambient.bls_fp_sqrt.equal true

end Crypto.BlsFpSqrt.X86_64.Standard.Ambient.Accelerated.bls_fp_sqrt
