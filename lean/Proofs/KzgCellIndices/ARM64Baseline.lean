import Proofs.KzgCellIndices.ARM64Trace
import Proofs.KzgCellIndices.ReadFootprint
import Proofs.AES128CTR.ARM64Timing
import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution localInstruction fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (TimingProfile instructionUnits RegisterFrame)

def inputCount (s : Arm64.State) : Nat := (s.readReg64 .x1).toNat

private theorem countValue (s : Arm64.State) :
    s.readReg64 .x1 = BitVec.ofNat 64 (inputCount s) := by
  apply BitVec.eq_of_toNat_eq
  unfold inputCount
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (s.readReg64 .x1).isLt]

def publicInput (s : Arm64.State) : List IndexBytes :=
  inputs s.mem.read64 (s.readReg64 .x0) (inputCount s)

def scope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (⟨base, 40⟩ : Region).Contains p ∨ (indicesRegion (s.readReg64 .x0) (inputCount s)).Contains p
  exclusive _ := False

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  loaded : (image base).CodeLoaded cpu.mem
  codeValid : (⟨base, 40⟩ : Region).Valid
  stackAligned : cpu.sp.toNat % 16 = 0
  aligned : inputCount cpu ≠ 0 → (cpu.readReg64 .x0).toNat % 8 = 0
  extent : (indicesRegion (cpu.readReg64 .x0) (inputCount cpu)).Valid
  inputReadable : ∀ p, (indicesRegion (cpu.readReg64 .x0) (inputCount cpu)).Contains p → cpu.mem.canRead p 1 = true
  rights : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Address} (call : Invocation base) :=
  BorrowEnvironment (scope base call.cpu) (fun _ => True)

structure Result {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  value : out.readReg64 .x0 = BitVec.ofNat 64 (check (publicInput call.cpu)).number
  returns : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = call.cpu.sp
  registers : RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved call.cpu out
  frame : ∀ p, (scope base call.cpu).protected p → out.mem.cells p = call.cpu.mem.cells p

inductive Costed (program : Arm64.Program) (profile : TimingProfile) {borrow : BorrowScope}
    (env : BorrowEnvironment borrow (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Nat → Prop where
  | nil (tick : Nat) (s : Arm64.State) : Costed program profile env tick s [] s 0
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr}
      {rest : List InstructionObservation} {cost : Nat}
      (allowed : localInstruction op = true)
      (running : (env.advance tick s).status = .Running)
      (fetch : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : Costed program profile env (tick + 1) (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) rest out cost) :
      Costed program profile env tick s (instructionObservation op (env.advance tick s) :: rest) out
        (profile.cost op (env.advance tick s) + cost)

private theorem costed {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation}
    (run : ScheduledExecution program env tick s events out) (profile : TimingProfile) :
    Costed program profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ (.localStep allowed)]
    exact .step allowed running fetched global safe ih

private theorem Costed.erase {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation} {profile : TimingProfile} {cost : Nat}
    (run : Costed program profile env tick s events out cost) :
    ScheduledExecution program env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

private theorem reads_all {base : Address} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true :=
  allowed_index_read _ _ _ _ call.extent inside call.inputReadable

private theorem invocation_local (indices : List IndexBytes) : (invocationCode indices).all localInstruction = true := by
  have guardAllowed : localInstruction guardEmpty = true := by decide +kernel
  simp [invocationCode, guardAllowed, scan_local]

theorem run_call {base : Address} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay (image base) call.cpu (invocationCode (publicInput call.cpu)) events serial ∧
      ScheduledExecution (image base) env 0 call.cpu events out ∧ events.length ≤ 5 * inputCount call.cpu + 3 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  let serial := runDecoded (invocationCode (publicInput s)) s
  obtain ⟨events, replay, effect, regs⟩ := native s (inputCount s) call.pc (s.readReg64 .x1).isLt
    (countValue s) call.loaded call.live (reads_all call)
  have allowed := invocation_local (publicInput s)
  obtain ⟨out, ran, cpu, memory⟩ := replay.scheduled allowed env call.rights 0 s rfl (fun _ _ => rfl)
  have count : events.length ≤ 5 * inputCount s + 3 := by
    rw [replay.event_count]
    simpa only [publicInput, inputs_length] using invocation_bound (publicInput s)
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  refine ⟨serial, out, events, replay, ran, count,
    ⟨(register .x0).trans effect.value,
      (congrArg Arm64.State.pc cpu).symm.trans effect.returnTo,
      (congrArg Arm64.State.status cpu).symm.trans (effect.running.trans call.live),
      (congrArg Arm64.State.sp cpu).symm.trans effect.stack,
      ⟨fun r h => (register _).trans (regs.regs r h),
        (congrArg Arm64.State.vregs cpu).symm.trans regs.vectors,
        (congrArg Arm64.State.fpsr cpu).symm.trans regs.fpsr,
        (congrArg Arm64.State.tpidrEl0 cpu).symm.trans regs.threadPointer⟩,
      ?_⟩, replay.borrowed_accesses allowed call.rights⟩
  intro p owner
  exact (memory p owner).symm.trans (congrArg (·.cells p) effect.memory)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound call := 5 * inputCount call.cpu + 3
  scheduled := fun {base} call env events out => ScheduledExecution (image base) env 0 call.cpu events out
  costed := fun {base} call env profile events out cost => Costed (image base) profile env 0 call.cpu events out cost
  samePublic a b := a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
    a.cpu.readReg64 .lr = b.cpu.readReg64 .lr ∧ publicInput a.cpu = publicInput b.cpu

namespace kzg_check_cell_indices

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, access⟩ := run_call call env
    exact ⟨out, events, ran, bound, result, fun e hit a selected =>
      (List.mem_singleton.mp selected).symm ▸ access e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have traces : eventsA = eventsB := by
      rw [replay_observations replayA, replay_observations replayB]
      unfold publicInput
      rw [invocation_observes (inputCount a.cpu) a.cpu (a.cpu.readReg64 .x1).isLt
          (countValue a.cpu) (reads_all a),
        invocation_observes (inputCount b.cpu) b.cpu (b.cpu.readReg64 .x1).isLt
          (countValue b.cpu) (reads_all b),
        a.pc, b.pc]
      change invocationTrace base a.cpu.sp (a.cpu.readReg64 .x0) (a.cpu.readReg64 .lr) (publicInput a.cpu) =
        invocationTrace base b.cpu.sp (b.cpu.readReg64 .x0) (b.cpu.readReg64 .lr) (publicInput b.cpu)
      rw [same.1, same.2.1, same.2.2.1, show publicInput a.cpu = publicInput b.cpu from same.2.2.2]
    rw [← traces] at runB
    exact ⟨outA, outB, eventsA, profile.traceCost eventsA, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end kzg_check_cell_indices
end Crypto.KzgCellIndices.ARM64
