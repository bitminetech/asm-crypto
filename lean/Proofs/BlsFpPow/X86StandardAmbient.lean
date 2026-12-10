import Proofs.BlsFpPow.X86StandardEqual
import Proofs.BlsFpPow.X86ADXEqual
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsFpPow.X86_64.Standard.Ambient

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

structure Call (accelerated : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  image : loaded (instructions accelerated) base cpu
  multiply : if accelerated then Crypto.BlsFpMul.X86_64.ADX.loaded (calleeBase true base) cpu else Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) cpu
  wrapperExtent : (wrapperArea accelerated base).Valid
  productExtent : (productArea accelerated base).Valid
  wrapperExecutable : ∀ i < byteLength (instructions accelerated), canonical (base + BitVec.ofNat 64 i) = true ∧ authority.executable (base + BitVec.ofNat 64 i)
  productExecutable : ∀ i < (productArea accelerated base).bytes,
    canonical ((productArea accelerated base).base + BitVec.ofNat 64 i) = true ∧
      authority.executable ((productArea accelerated base).base + BitVec.ofNat 64 i)
  codeDisjoint : ∀ p, (scope accelerated base cpu).exclusive p →
    ¬((wrapperArea accelerated base).Contains p ∨ (productArea accelerated base).Contains p)
  calleeTarget : canonical (calleeBase accelerated base) = true
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 936 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  input : Crypto.BlsFpMul.X86_64.Readable (baseArea cpu) authority
  exponent : Crypto.BlsFpMul.X86_64.Readable (exponentArea cpu) authority
  savedReturn : Crypto.BlsFpMul.X86_64.Readable (returnArea cpu) authority
  one : Crypto.BlsFpMul.X86_64.Readable (oneArea accelerated base) authority
  constants : Crypto.BlsFpMul.X86_64.Readable (poolArea accelerated base) authority
  outputExtent : (outputArea cpu).Valid
  outputWrite : ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  outputInput : (outputArea cpu).Disjoint (baseArea cpu)
  stackInput : (frame cpu).Disjoint (baseArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  stackExponent : (frame cpu).Disjoint (exponentArea cpu)
  stackReturn : (frame cpu).Disjoint (returnArea cpu)
  stackOne : (frame cpu).Disjoint (oneArea accelerated base)
  stackPool : (frame cpu).Disjoint (poolArea accelerated base)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputReturn : (outputArea cpu).Disjoint (returnArea cpu)
  outputPool : (outputArea cpu).Disjoint (poolArea accelerated base)
  outputOne : (outputArea cpu).Disjoint (oneArea accelerated base)
  inputAligned : (baseArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  poolAligned : (poolArea accelerated base).base.toNat % 8 = 0
  oneMatch : (Crypto.BlsFpMul.X86_64.readLimbs cpu.mem (oneArea accelerated base).base).value = montgomeryOne
  poolMatch : if accelerated then Crypto.BlsFpMul.X86_64.ADX.modulusWords cpu (calleeBase true base) = modulusWords else Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (calleeBase false base) = modulusWords
  inverseMatch : if accelerated then Crypto.BlsFpMul.X86_64.ADX.constantWord cpu (calleeBase true base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse else Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (calleeBase false base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalInput : (Crypto.BlsFpMul.X86_64.readLimbs cpu.mem (baseArea cpu).base).value < modulus

private def clippedAuthority {accelerated : Bool} {base : Val} (c : Call accelerated base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope accelerated base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope accelerated base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧
      ((wrapperArea accelerated base).Contains p ∨ (productArea accelerated base).Contains p)⟩

private def clipped {accelerated : Bool} {base : Val} (c : Call accelerated base) :
    Invocation accelerated base := by
  refine {
    cpu := c.cpu
    pc := c.pc
    active := c.active
    image := c.image
    multiply := c.multiply
    wrapperExtent := c.wrapperExtent
    productExtent := c.productExtent
    calleeTarget := c.calleeTarget
    returnTarget := c.returnTarget
    stackAvailable := c.stackAvailable
    stackAligned := c.stackAligned
    outputExtent := c.outputExtent
    outputInput := c.outputInput
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    stackExponent := c.stackExponent
    stackReturn := c.stackReturn
    stackOne := c.stackOne
    stackPool := c.stackPool
    outputExponent := c.outputExponent
    outputReturn := c.outputReturn
    outputPool := c.outputPool
    outputOne := c.outputOne
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    exponentAligned := c.exponentAligned
    poolAligned := c.poolAligned
    oneMatch := c.oneMatch
    poolMatch := c.poolMatch
    inverseMatch := c.inverseMatch
    canonicalInput := c.canonicalInput
    authority := clippedAuthority c
    wrapperRights := ?_
    productRights := ?_
    stackRead := ?_
    stackWrite := ?_
    input := ?_
    exponent := ?_
    savedReturn := ?_
    one := ?_
    constants := ?_
    outputWrite := ?_
    permissions := ?_ }
  · refine ⟨?_, fun p hx hw => c.codeDisjoint p hw.2 hx.2⟩
    intro i hi
    exact ⟨(c.wrapperExecutable i hi).1, (c.wrapperExecutable i hi).2,
      .inl (caller_region_contains_offset _ c.wrapperExtent i hi)⟩
  · cases accelerated
    all_goals
      refine ⟨?_, fun p hx hw => c.codeDisjoint p hw.2 hx.2⟩
      intro i hi
      exact ⟨(c.productExecutable i hi).1, (c.productExecutable i hi).2,
        .inr (caller_region_contains_offset _ c.productExtent i hi)⟩
  · intro p hit
    exact ⟨(c.stackRead p hit).1, (c.stackRead p hit).2, .inr (.inl hit)⟩
  · intro p hit
    exact ⟨(c.stackWrite p hit).1, (c.stackWrite p hit).2, .inl hit⟩
  · exact ⟨c.input.1, fun p hit => ⟨(c.input.2 p hit).1, (c.input.2 p hit).2,
      .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨hit, fun out => c.outputInput p ⟨out, hit⟩⟩))))))⟩⟩
  · exact ⟨c.exponent.1, fun p hit => ⟨(c.exponent.2 p hit).1, (c.exponent.2 p hit).2,
      .inl (.inr (.inr (.inr (.inr (.inl hit)))))⟩⟩
  · exact ⟨c.savedReturn.1, fun p hit => ⟨(c.savedReturn.2 p hit).1, (c.savedReturn.2 p hit).2,
      .inl (.inr (.inr (.inr (.inr (.inr (.inl hit))))))⟩⟩
  · exact ⟨c.one.1, fun p hit => ⟨(c.one.2 p hit).1, (c.one.2 p hit).2,
      .inl (.inr (.inr (.inr (.inl hit))))⟩⟩
  · exact ⟨c.constants.1, fun p hit => ⟨(c.constants.2 p hit).1, (c.constants.2 p hit).2,
      .inl (.inr (.inr (.inl hit)))⟩⟩
  · intro p hit
    exact ⟨(c.outputWrite p hit).1, (c.outputWrite p hit).2, .inr hit⟩
  · exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (h.2.elim Or.inl (fun q => .inr (.inl q)))⟩

private theorem authority_subset {accelerated : Bool} {base : Val} (c : Call accelerated base) :
    Subset (clippedAuthority c) c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

private theorem weaken_wrapper {accelerated : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {events : List Event} (subset : Subset a b) (run : WrapperReplay accelerated base a s events t) :
    WrapperReplay accelerated base b s events t := by
  induction run with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_StandardCall {base : Val} {a b : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay base a s ops events t) :
    Crypto.BlsFpMul.X86_64.StandardCall.Replay base b s ops events t := by
  induction run with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_ADX {base : Val} {a b : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpMul.X86_64.ADX.Replay base a s ops events t) :
    Crypto.BlsFpMul.X86_64.ADX.Replay base b s ops events t := by
  induction run with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_native {accelerated : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {events : List Event} (subset : Subset a b) (run : Native accelerated base a s events t) :
    Native accelerated base b s events t := by
  induction run with
  | done => exact .done _ _ _ _
  | wrapper steps _ ih => exact .wrapper (weaken_wrapper subset steps) (ih subset)
  | baseline steps _ ih => exact .baseline (weaken_StandardCall subset steps) (ih subset)
  | accelerated steps _ ih => exact .accelerated (weaken_ADX subset steps) (ih subset)

private theorem weaken_scheduled_0 {accelerated : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : WrapperSchedule accelerated base a env tick s events t) :
    WrapperSchedule accelerated base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_scheduled_1 {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpMul.X86_64.StandardCall.ScheduledExecution base a env tick s events t) :
    Crypto.BlsFpMul.X86_64.StandardCall.ScheduledExecution base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_scheduled_2 {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : Crypto.BlsFpMul.X86_64.ADX.ScheduledExecution base a env tick s events t) :
    Crypto.BlsFpMul.X86_64.ADX.ScheduledExecution base b env tick s events t := by
  induction run with
  | nil tick s => exact .nil tick s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken subset grants) ih

private theorem weaken_scheduled {accelerated : Bool} {base : Val} {a b : Authority} {s t : Cpu}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {events : List Event} (subset : Subset a b)
    (run : LinkedSchedule accelerated base a env tick s events t) :
    LinkedSchedule accelerated base b env tick s events t := by
  induction run with
  | done => exact .done _ _
  | wrapper steps _ ih => exact .wrapper (weaken_scheduled_0 subset steps) ih
  | baseline profile steps _ ih => exact .baseline profile (weaken_scheduled_1 subset steps) ih
  | accelerated profile steps _ ih => exact .accelerated profile (weaken_scheduled_2 subset steps) ih

def Call.Environment {accelerated : Bool} {base : Val} (c : Call accelerated base) :=
  Crypto.X86_64.Environment (scope accelerated base c.cpu)

def Call.exponentWords {accelerated : Bool} {base : Val} (c : Call accelerated base) :=
  Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (exponentArea c.cpu).base

structure SamePublic {accelerated : Bool} {base : Val} (c d : Call accelerated base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : (baseArea c.cpu).base = (baseArea d.cpu).base
  exponentPointer : (exponentArea c.cpu).base = (exponentArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  exponent : c.exponentWords.value = d.exponentWords.value
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

def instructionBound (accelerated : Bool) : Nat :=
  if accelerated then ADX.instructionBound else StandardCall.instructionBound

def stackBound : Nat := 944

structure CallResult {accelerated : Bool} {base : Val} (c : Call accelerated base) (out : Cpu) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (bytes c.exponentWords)
  status : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saves : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  platform : Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu
  frame : ∀ p, (scope accelerated base c.cpu).protected p → ¬(scope accelerated base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

def Scheduled {accelerated : Bool} {base : Val} (c : Call accelerated base)
    (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule accelerated base c.authority env 0 c.cpu events out ∧
    ∃ serialOut, Native accelerated base c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scope accelerated base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p

private theorem ambient_run {accelerated : Bool} {base : Val} (c : Call accelerated base) (env : c.Environment)
    {serialOut : Cpu} {events : List Event} (path : Native accelerated base (clipped c).authority c.cpu events serialOut)
    (result : Result (clipped c) serialOut) :
    ∃ out, Scheduled c env events out ∧ CallResult c out ∧
      ∀ e ∈ events, CallAccess (scope accelerated base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, run, value, grants⟩ := scheduled_value (clipped c) env path result
  have subset := authority_subset c
  have serialFrame (p : Val) (outside : ¬(scope accelerated base c.cpu).exclusive p) :
      serialOut.mem.read p = c.cpu.mem.read p :=
    path.keeps_unwritable p (fun h => outside h.2)
  exact ⟨out, ⟨weaken_scheduled subset run, serialOut, weaken_native subset path, serialFrame⟩,
    ⟨value.value, value.status, value.pc, value.stack, value.live, value.saves, value.platform, value.frame⟩, grants⟩

private theorem paired {accelerated : Bool} {base : Val} {a b : Call accelerated base} (pub : SamePublic a b) :
    ∃ outA outB events, events.length ≤ instructionBound accelerated ∧
      Native accelerated base (clipped a).authority a.cpu events outA ∧
      Native accelerated base (clipped b).authority b.cpu events outB ∧
      Result (clipped a) outA ∧ Result (clipped b) outB := by
  cases accelerated
  · exact StandardCall.paired ⟨pub.stack, pub.input, pub.output, pub.exponentPointer, pub.exponent, pub.link⟩
  · exact ADX.paired ⟨pub.stack, pub.input, pub.output, pub.exponentPointer, pub.exponent, pub.link⟩

def specification (accelerated : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call accelerated
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope accelerated base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallResult
  stepBound := fun _ => instructionBound accelerated
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_pow

def requirements (accelerated : Bool) : Stateless.Requirements := (specification accelerated).requirements

theorem equal (accelerated : Bool) : Stateless.Equal (requirements accelerated) := by
  refine (specification accelerated).equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, events, count, path, _, result, _⟩ := paired self
    obtain ⟨out, run, value, grants⟩ := ambient_run c env path result
    exact ⟨out, events, run, count, value, fun e he p hp => (List.mem_singleton.mp hp).symm ▸ grants e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, pathA, pathB, valueA, valueB⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := ambient_run a envA pathA valueA
    obtain ⟨outB, runB, _, _⟩ := ambient_run b envB pathB valueB
    exact ⟨outA, outB, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_pow
end Crypto.BlsFpPow.X86_64.Standard.Ambient

namespace Crypto.BlsFpPow.X86_64.Standard.Ambient.Baseline.bls_fp_pow

def requirements : Crypto.Baseline.Stateless.Requirements := Ambient.bls_fp_pow.requirements false

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Ambient.bls_fp_pow.equal false

end Crypto.BlsFpPow.X86_64.Standard.Ambient.Baseline.bls_fp_pow

namespace Crypto.BlsFpPow.X86_64.Standard.Ambient.Accelerated.bls_fp_pow

def requirements : Crypto.Baseline.Stateless.Requirements := Ambient.bls_fp_pow.requirements true

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Ambient.bls_fp_pow.equal true

end Crypto.BlsFpPow.X86_64.Standard.Ambient.Accelerated.bls_fp_pow
