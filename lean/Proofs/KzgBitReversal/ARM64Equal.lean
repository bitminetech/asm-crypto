import Proofs.KzgBitReversal.ARM64Trace
import Proofs.KzgBitReversal.ARM64Outside
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.KzgCellIndices.ARM64 (replay_observations)

def codeRegion (base : Address) : Region := ⟨base, 92⟩

def scope (base : Address) (array : Region) : BorrowScope where
  shared := (codeRegion base).Contains
  exclusive := array.Contains

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  imageLoaded : (image base).CodeLoaded cpu.mem
  codeValid : (codeRegion base).Valid
  stackAligned : cpu.sp.toNat % 16 = 0
  bits : Nat
  bitsPositive : 0 < bits
  bitsFit : bits < 64
  stride : Nat
  multiple : stride % 16 = 0
  lengthArg : cpu.readReg64 .x1 = BitVec.ofNat 64 (2 ^ bits)
  sizeArg : cpu.readReg64 .x2 = BitVec.ofNat 64 stride
  extent : (arena (cpu.readReg64 .x0) bits stride).Valid
  readable : ∀ p, (arena (cpu.readReg64 .x0) bits stride).Contains p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (arena (cpu.readReg64 .x0) bits stride).Contains p → cpu.mem.canWrite p 1 = true
  rights : ScopedPermissions (scope base (arena (cpu.readReg64 .x0) bits stride)) cpu.mem

abbrev Invocation.array {base : Address} (call : Invocation base) : Region :=
  arena (call.cpu.readReg64 .x0) call.bits call.stride

abbrev Invocation.Environment {base : Address} (call : Invocation base) :=
  BorrowEnvironment (scope base call.array) (fun _ => True)

theorem Invocation.extentFits {base : Address} (call : Invocation base) :
    2 ^ call.bits * call.stride ≤ 2 ^ 64 := by
  have h := call.extent
  change (call.cpu.readReg64 .x0).toNat + 2 ^ call.bits * call.stride ≤ 2 ^ 64 at h
  omega

theorem Invocation.grants {base : Address} (call : Invocation base) :
    arenaGrants (call.cpu.readReg64 .x0) call.bits call.stride call.cpu.mem := by
  intro i j inside
  let off := i.val * call.stride + 8 * j
  have fits : off + 8 ≤ call.array.bytes := by
    have next := Nat.mul_le_mul_right call.stride (show i.val + 1 ≤ 2 ^ call.bits from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at next
    change off + 8 ≤ 2 ^ call.bits * call.stride
    dsimp [off]
    omega
  exact ⟨caller_region_read _ _ call.extent call.readable _ _ fits,
    caller_region_write _ _ call.extent call.writable _ _ fits⟩

structure Result {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  result : entries (bits := call.bits) (stride := call.stride) (call.cpu.readReg64 .x0) out.mem.read8 =
    reference (entries (call.cpu.readReg64 .x0) call.cpu.mem.read8)
  returns : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = call.cpu.sp
  registers : RegisterFrame nativeSaved call.cpu out
  frame : ∀ p, (scope base call.array).protected p → ¬call.array.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

structure TimingProfile where
  cost : Arm64.Instr → Arm64.State → Nat
  publicCost : InstructionObservation → Nat
  law : ∀ i s, allowedInstruction i = true → cost i s = publicCost (instructionObservation i s)

def instructionUnits : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List InstructionObservation) : Nat :=
  (events.map profile.publicCost).sum

inductive Costed (program : Arm64.Program) (profile : TimingProfile) {borrow : BorrowScope}
    (env : BorrowEnvironment borrow (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Nat → Prop where
  | nil (tick : Nat) (s : Arm64.State) : Costed program profile env tick s [] s 0
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr}
      {rest : List InstructionObservation} {cost : Nat}
      (allowed : allowedInstruction op = true)
      (running : (env.advance tick s).status = .Running)
      (fetch : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : Costed program profile env (tick + 1) (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) rest out cost) :
      Costed program profile env tick s (instructionObservation op (env.advance tick s) :: rest) out
        (profile.cost op (env.advance tick s) + cost)

theorem costed {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation}
    (run : ScheduledExecution program env tick s events out) (profile : TimingProfile) :
    Costed program profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ allowed]
    exact .step allowed running fetched global safe ih

theorem Costed.erase {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation} {profile : TimingProfile} {cost : Nat}
    (run : Costed program profile env tick s events out cost) : ScheduledExecution program env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

def stepBound (bits stride : Nat) : Nat := 5 + 2 ^ bits * (12 + 6 * (stride / 16))

theorem run_call {base : Address} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay (image base) call.cpu (invocationCode call.bits call.stride) events serial ∧
      ScheduledExecution (image base) env 0 call.cpu events out ∧
      events.length ≤ stepBound call.bits call.stride ∧ Result call out ∧
      ∀ e ∈ events, CallAccess (scope base call.array) (observedAccessEvent e) := by
  let serial := runDecoded (invocationCode call.bits call.stride) call.cpu
  obtain ⟨events, replay⟩ := invocation_replay call.bits call.stride call.cpu call.pc call.imageLoaded
    call.live call.bitsPositive call.bitsFit call.multiple call.extentFits call.sizeArg call.lengthArg call.grants
  have effect := serial_call call.bits call.stride call.cpu call.bitsPositive call.bitsFit call.multiple
    call.extentFits call.sizeArg call.lengthArg call.grants
  obtain ⟨allowed, frame⟩ := invocation_allowed call.bits call.stride
  obtain ⟨out, scheduled, cpu, memory⟩ := replay_scheduled replay allowed env call.rights 0 call.cpu
    rfl (fun _ _ => rfl)
  have touched := borrowed_accesses replay allowed call.rights
  have cpuEquals (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  have abi := decoded_frame _ call.cpu frame
  refine ⟨serial, out, events, replay, scheduled, ?_, ⟨?_, (congrArg Arm64.State.pc cpu).symm.trans effect.returns,
    (congrArg Arm64.State.status cpu).symm.trans (effect.live.trans call.live),
    (congrArg Arm64.State.sp cpu).symm.trans effect.stack,
    ⟨fun r saved => (cpuEquals _).trans (abi.regs r saved),
      (congrArg Arm64.State.vregs cpu).symm.trans abi.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans abi.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩, ?_⟩, touched⟩
  · rw [replay.event_count]
    exact invocation_bound _ _
  · rw [← effect.result]
    funext i j
    let a := address (call.cpu.readReg64 .x0) i j
    have inside : (scope base call.array).protected a := Or.inr (address_in_arena call.extent i j)
    exact read8_of_cell a (memory a inside).symm
  · intro p held outside
    exact (memory p held).symm.trans
      (replay_outside replay (invocation_sites call.bits call.stride) p
        (fun event seen h => outside ((touched event seen).2.1 p h)))

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.array
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound call := stepBound call.bits call.stride
  scheduled := fun {base} call env events out => ScheduledExecution (image base) env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => Costed (image base) profile env 0 call.cpu events out cost
  samePublic a b := a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
    a.cpu.readReg64 .lr = b.cpu.readReg64 .lr ∧ a.bits = b.bits ∧ a.stride = b.stride

namespace kzg_bit_reversal

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) (fun run => run.erase)
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, access⟩ := run_call call env
    exact ⟨out, events, ran, bound, result, fun e hit a selected =>
      (List.mem_singleton.mp selected).symm ▸ access e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have traces : eventsA = eventsB := by
      rw [replay_observations replayA, replay_observations replayB,
        invocation_observes a.bits a.stride a.cpu a.live a.bitsPositive a.bitsFit a.multiple a.extentFits
          a.sizeArg a.lengthArg a.grants,
        invocation_observes b.bits b.stride b.cpu b.live b.bitsPositive b.bitsFit b.multiple b.extentFits
          b.sizeArg b.lengthArg b.grants, a.pc, b.pc]
      rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2]
    rw [← traces] at runB
    exact ⟨outA, outB, eventsA, profile.traceCost eventsA, costed runA profile, costed runB profile⟩

end kzg_bit_reversal
end Crypto.KzgBitReversal.ARM64
