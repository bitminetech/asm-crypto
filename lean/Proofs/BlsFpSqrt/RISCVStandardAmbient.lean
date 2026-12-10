import Proofs.BlsFpSqrt.RISCVStandardEqual
import Proofs.BlsFpSqrt.RISCVStandardPowerView

set_option maxRecDepth 20000

namespace Crypto.BlsFpSqrt.RISCV64.Standard.Ambient

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  codeAligned : base.toNat % 2 = 0
  image : ∀ (i : Image), loaded i.bytes (i.address base) cpu
  imagePlacement : ∀ (i : Image), ChunkCodePlacement i.bytes (i.address base) cpu.mem
  powerImage : Crypto.BlsFpPow.RISCV64.Standard.Code (calleeBase base 0) cpu
  powerPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (calleeBase base 0) cpu.mem
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1216 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1216
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  literal : Window (exponentArea base)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  aliases : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRead : ∀ p, (exponentArea base).Contains p → cpu.mem.canRead p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = exponent
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : inputValue cpu < modulus

private theorem scope_view (base : Addr) (sc : BorrowScope) (s : CPU) :
    scope base (view sc s) = scope base s := rfl

private theorem readLimbs_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

private theorem clip_placement {sc : BorrowScope} {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (placed : ChunkCodePlacement bytes p m)
    (held : ∀ i < byteLength bytes + 2, sc.protected (p + BitVec.ofNat 64 i)) :
    ChunkCodePlacement bytes p (restrictMem sc m) := by
  exact ⟨placed.window, (restricted_exec held).trans placed.executable, placed.packed⟩

private theorem clip_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.protected p) (grant : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  have each : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read each).trans grant

private theorem clip_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.exclusive p) (grant : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  have each : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write each).trans grant


private theorem exclusive_cell (sc : BorrowScope) (m : Arm64.Memory) (p : Addr)
    (owned : sc.exclusive p) : (restrictMem sc m).cells p = m.cells p := by
  unfold restrictMem Crypto.BlsFpSqrt.ARM64.Restricted.restrictPerm
  have held : sc.protected p := .inr owned
  rcases h : m.cells p with _ | ⟨_ | perm, byte⟩
  · simp [h]
  · simp [h, held]
  · cases perm <;> simp [h, held, owned]

private theorem inputValue_view (sc : BorrowScope) (s : CPU) :
    inputValue (view sc s) = inputValue s := by
  simp only [inputValue, inputArea, view_register, view_mem, readLimbs_view]

private theorem placement {base : Addr} (c : Call base)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1) : Placement base (scope base c.cpu) := by
  refine ⟨?_, ⟨?_, ?_⟩, ram⟩
  · intro i j fits
    exact .inl (.inl ⟨i, caller_region_contains_offset (imageArea base i) (c.imagePlacement i).window.noWrap j fits⟩)
  · intro j fits
    exact .inl (.inr (.inl (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j fits)))
  · intro j fits
    rw [child_base]
    exact .inl (.inl ⟨.multiply, caller_region_contains_offset (imageArea base .multiply)
      (c.imagePlacement .multiply).window.noWrap j fits⟩)

private noncomputable def clip {base : Addr} (c : Call base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    codeAligned := c.codeAligned
    image := ?_
    imagePlacement := ?_
    powerImage := ?_
    powerPlacement := ?_
    returnAligned := c.returnAligned
    stackAligned := c.stackAligned
    stackAvailable := c.stackAvailable
    stackRAM := c.stackRAM
    input := c.input
    output := c.output
    literal := c.literal
    pool := c.pool
    one := c.one
    aliases := c.aliases
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    separated := c.separated
    inputRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    exponentRead := ?_
    oneRead := ?_
    poolRead := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_
    permissions := restricted_scope _ _ }
  · intro i j h
    simpa only [view_mem, restricted_read8] using c.image i j h
  · intro i
    exact clip_placement (c.imagePlacement i) (fun j fits =>
      .inl (.inl ⟨i, caller_region_contains_offset (imageArea base i) (c.imagePlacement i).window.noWrap j fits⟩))
  · intro j h
    simpa only [view_mem, restricted_read8] using c.powerImage j h
  · exact clip_placement c.powerPlacement (fun j fits =>
      .inl (.inr (.inl (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j fits))))
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inr (.inr
      ⟨h, fun out => c.aliases p ⟨out, h⟩⟩)))))) (c.inputRead p h)
  · exact fun p h => clip_read (.inr (.inr h)) (c.stackRead p h)
  · exact fun p h => clip_write (.inr h) (c.stackWrite p h)
  · exact fun p h => clip_write (.inl h) (c.outputWrite p h)
  · exact fun p h => clip_read (.inl (.inr (.inr (.inl h)))) (c.exponentRead p h)
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.oneRead p h)
  · exact fun p h => clip_read (.inl (.inr (.inr (.inr (.inl h))))) (c.poolRead p h)
  · simpa only [view_mem, readLimbs_view] using c.exponentMatch
  · simpa only [view_mem, readLimbs_view] using c.oneMatch
  · simpa only [view_mem, readLimbs_view] using c.poolMatch
  · simpa only [view_mem, restricted_read64] using c.inverseMatch
  · exact (inputValue_view sc c.cpu).symm ▸ c.inputReduced

private theorem widen_loaded (scope : BorrowScope) {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (code : Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec ((restrictMem scope m).read8 a)) p bytes) :
    Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec (m.read8 a)) p bytes := by
  intro i hi
  simpa only [restricted_read8] using code i hi

private theorem widen_placement (scope : BorrowScope) {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (given : ChunkCodePlacement bytes p (restrictMem scope m)) :
    ChunkCodePlacement bytes p m := by
  refine ⟨given.window, ?_, given.packed⟩
  have held (i : Nat) (hi : i < byteLength bytes + 2) : scope.protected (p + BitVec.ofNat 64 i) :=
    (restricted_scope scope m).exec _ ((allPerm_true_iff _ _ _ _).mp given.executable i hi)
  simpa only [restricted_exec held] using given.executable

private theorem restore_path {base : Addr} {sc : BorrowScope} {small out : CPU}
    {events : List (List Access)} (run : Native base small events out) (actual : CPU)
    (initial : small = view sc actual) :
    ∃ final, Native base actual events final ∧ out = view sc final ∧
      ∀ p, ¬sc.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction run generalizing actual with
  | done => exact ⟨actual, .done _, initial, fun _ _ => rfl⟩
  | block i code placement path rest ih =>
    obtain ⟨mid, replay, eq, first⟩ := restore_poly path actual initial
    obtain ⟨final, tail, seen, frame⟩ := ih mid eq
    rw [initial] at code placement
    exact ⟨final, .block i (widen_loaded sc code) (widen_placement sc placement) replay tail, seen,
      fun p away => (frame p away).trans (first p away)⟩
  | power path rest ih =>
    obtain ⟨mid, replay, eq, first⟩ := restore_power path actual initial
    obtain ⟨final, tail, seen, frame⟩ := ih mid eq
    exact ⟨final, .power replay tail, seen, fun p away => (frame p away).trans (first p away)⟩

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readLimbs out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  code : out.reg 10#5 = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p


def stackBound : Nat := 1216

def Scheduled {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution c env events out ∧
    ∃ serial, Native base c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

set_option maxHeartbeats 3000000 in
private theorem run_scheduled {base : Addr} (c : Call base) (env : c.Environment)
    {small : CPU} {events : List (List Access)} (path : Native base (clip c).cpu events small)
    (result : SerialResult (clip c) small)
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → small.reg r = c.cpu.reg r) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  have initial : (clip c).cpu = view (scope base c.cpu) c.cpu := rfl
  have rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
    simpa only [initial, scope_view] using path.borrowed (clip c).permissions
  obtain ⟨serial, full, same, frame⟩ := restore_path path c.cpu initial
  have held := placement c env.ram
  obtain ⟨out, walk, agree⟩ := full.schedule env.schedule held rights 0 c.cpu (BorrowAgreement.refl _ _)
  obtain ⟨final, sail, state, system⟩ := walk.to_sail held rights env.board env.initial
  have reads : ReadSame out.mem serial.mem (outputArea c.cpu) :=
    fun p here => (agree.memory p (.inr (.inl here))).symm
  have limbs := reads.limbs c.output.extent (by change 48 ≤ 48; decide)
  have reg (r : Reg) : out.reg r = small.reg r := by
    rw [same, view_register]
    simp only [CPU.reg, agree.registers]
  have input : inputValue (clip c).cpu = inputValue c.cpu := inputValue_view _ _
  have pc : out.pc = small.pc := by rw [same, view_pc]; exact agree.pc.symm
  refine ⟨out, ⟨⟨final, sail, state, system⟩, serial, full, frame⟩,
    ⟨?_, ?_, (reg _).trans (result.code.trans (by rw [input])), pc.trans result.pc, (reg _).trans result.stack,
      fun i => (reg _).trans (result.saved i), fun r hr => (reg r).trans (platform r hr),
      fun p held stack output => (agree.memory p held).symm.trans (frame p (fun h => h.elim output stack))⟩, ?_⟩
  · intro n found
    have value := result.value n (input ▸ found)
    rw [same, view_mem, readLimbs_view] at value
    rw [limbs]
    exact value
  · intro none p hit
    have unchanged := result.failure (input ▸ none) p hit
    have owned : (scope base c.cpu).exclusive p := .inl hit
    rw [same, initial, view_mem, view_mem, exclusive_cell _ _ _ owned, exclusive_cell _ _ _ owned] at unchanged
    exact (reads p hit).trans unchanged
  · intro e he a ha
    obtain ⟨access, member, rfl⟩ := List.mem_map.mp ha
    exact rights e he access member

structure SamePublic {base : Addr} (c d : Call base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5
  status : accepted c.cpu = accepted d.cpu


private theorem paired {base : Addr} {c d : Call base} (pub : SamePublic c d) :
    ∃ s t events, events.length ≤ instructionBound ∧
      Native base (clip c).cpu events s ∧ Native base (clip d).cpu events t ∧
      SerialResult (clip c) s ∧ SerialResult (clip d) t ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = c.cpu.reg r) ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = d.cpu.reg r) :=
  Standard.paired (c := clip c) (d := clip d)
    ⟨pub.stack, pub.input, pub.output, pub.link, by
      change (reference (inputValue (view _ c.cpu))).isSome =
        (reference (inputValue (view _ d.cpu))).isSome
      simpa only [inputValue_view] using pub.status⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_sqrt

theorem core_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, events, count, path, _, result, _, platform, _⟩ := paired self
    obtain ⟨out, run, value, grants⟩ := run_scheduled c env path result platform
    exact ⟨out, events, run, count, value, grants⟩
  · intro base c d envS envT known profile
    obtain ⟨_, _, events, _, pathS, pathT, resultS, resultT, platformS, platformT⟩ := paired known
    obtain ⟨outS, runS, _, _⟩ := run_scheduled c envS pathS resultS platformS
    obtain ⟨outT, runT, _, _⟩ := run_scheduled d envT pathT resultT platformT
    exact ⟨outS, outT, events, _, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

def ScheduledFailure : Prop :=
  ∀ {base : Addr} (c : Call base) (env : c.Environment), reference (inputValue c.cpu) = none →
    ∃ out events, Scheduled c env events out ∧ Result c out ∧ events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p

def requirements : Stateless.Requirements :=
  { specification.requirements with referenceAndSafety := specification.Complete ∧ ScheduledFailure }

theorem equal : Stateless.Equal requirements := by
  refine ⟨⟨core_equal.referenceAndSafety, ?_⟩, core_equal.concurrentExecution,
    core_equal.publicControlAndAddresses, core_equal.permittedDisclosures,
    core_equal.instructionTiming, core_equal.leafAndEffects⟩
  intro base c env no
  have failed : accepted (clip c).cpu = false := by
    change (reference (inputValue (view _ c.cpu))).isSome = false
    simp only [inputValue_view, no]
    rfl
  obtain ⟨_, events, bound, native, result, platform, footprint⟩ := failure_paired (clip c) failed
  obtain ⟨out, scheduled, value, _⟩ := run_scheduled c env native result platform
  exact ⟨out, events, scheduled, value, bound, footprint⟩
#print axioms equal
end bls_fp_sqrt
end Crypto.BlsFpSqrt.RISCV64.Standard.Ambient
