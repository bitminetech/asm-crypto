import Proofs.KzgCellIndices.ARM64Trace
import Proofs.KzgCellIndices.ReadFootprint
import Proofs.AES128CTR.ARM64Timing
import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.HMACSHA256.BorrowedNative
import Models.ARM64CallFrame

namespace Crypto.KzgCellIndices.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Reference.KzgCellIndices
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution localInstruction fragment_replay checkStraightLine_permitted local_interleaving)
open Crypto.AES128CTR.ARM64 (TimingProfile instructionUnits RegisterFrame)

def inputCount (s : Arm64.State) : Nat := (loadedCount s).toNat

def countRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 8⟩

def publicInput (s : Arm64.State) : List IndexBytes :=
  inputs s.mem.read64 (s.readReg64 .x0) (inputCount s)

def scope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (⟨base, 44⟩ : Region).Contains p ∨ (countRegion s).Contains p ∨ (indicesRegion (s.readReg64 .x0) (inputCount s)).Contains p
  exclusive _ := False

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  loaded : (image base).CodeLoaded cpu.mem
  codeValid : (⟨base, 44⟩ : Region).Valid
  stackAligned : cpu.sp.toNat % 16 = 0
  aligned : inputCount cpu ≠ 0 → (cpu.readReg64 .x0).toNat % 8 = 0
  countAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  countValid : (countRegion cpu).Valid
  countReadable : ∀ p, (countRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  extent : (indicesRegion (cpu.readReg64 .x0) (inputCount cpu)).Valid
  inputReadable : ∀ p, (indicesRegion (cpu.readReg64 .x0) (inputCount cpu)).Contains p → cpu.mem.canRead p 1 = true

def Invocation.Environment {base : Address} (call : Invocation base) :=
  BorrowEnvironment (scope base call.cpu) (fun _ => True)

structure Result {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  value : out.readReg64 .x0 = BitVec.ofNat 64 (upstreamStatus (publicInput call.cpu))
  returns : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = call.cpu.sp
  registers : RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved call.cpu out
  frame : ∀ p, (scope base call.cpu).protected p → out.mem.cells p = call.cpu.mem.cells p

private theorem reads_all {base : Address} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * j)) 8 = true :=
  allowed_index_read _ _ _ _ call.extent inside call.inputReadable

private theorem count_read {base : Address} (call : Invocation base) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x1) 8 = true := by
  have := caller_region_read call.cpu.mem (countRegion call.cpu) call.countValid
    call.countReadable 0 8 (by change 8 ≤ 8; decide)
  simpa [countRegion] using this

private theorem invocation_local (indices : List IndexBytes) : (pointerCode indices).all localInstruction = true := by
  have guardAllowed : localInstruction guardEmpty = true := by decide +kernel
  have loadAllowed : localInstruction loadCount = true := by decide +kernel
  simp [pointerCode, invocationCode, loadAllowed, guardAllowed, scan_local]

private abbrev Owns (borrow : BorrowScope) (events : List InstructionObservation) :=
  ∀ e ∈ events, CallAccess borrow (observedAccessEvent e)

private theorem own_observation {borrow : BorrowScope} {pc next sp : Address}
    {data : List DataAccess} (code : Window borrow.protected pc 4)
    (reads : ∀ a ∈ data, a.write = false ∧ Window borrow.protected a.address a.bytes) :
    CallAccess borrow (observedAccessEvent (observation pc next sp data)) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro _ (⟨j, fit, rfl⟩ | ⟨a, hit, _, j, fit, rfl⟩)
    · exact code j fit
    · exact (reads a hit).2 j fit
  · rintro _ ⟨a, hit, write, _, _, _⟩
    rw [(reads a hit).1] at write
    contradiction

private theorem own_empty {borrow : BorrowScope} {pc next sp : Address}
    (code : Window borrow.protected pc 4) :
    CallAccess borrow (observedAccessEvent (observation pc next sp)) :=
  own_observation code (by simp)

private theorem own_read {borrow : BorrowScope} {pc next sp ptr : Address}
    (code : Window borrow.protected pc 4) (data : Window borrow.protected ptr 8) :
    CallAccess borrow (observedAccessEvent (observation pc next sp [⟨false, ptr, 8⟩])) :=
  own_observation code (by rintro _ hit; obtain rfl := List.mem_singleton.mp hit; exact ⟨rfl, data⟩)

private theorem own_finish {borrow : BorrowScope} {pc sp link : Address}
    (code : Window borrow.protected pc 8) : Owns borrow (finishTrace pc sp link) := by
  intro e hit
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact own_empty (by simpa using code.sub 0 4 (by decide))
  · exact own_empty (code.sub 4 4 (by decide))

private theorem own_scan {borrow : BorrowScope} {pc sp link : Address}
    (code : Window borrow.protected pc 36) (indices : List IndexBytes) (ptr : Address)
    (region : Window borrow.protected ptr (8 * indices.length)) :
    Owns borrow (scanTrace pc sp ptr link indices) := by
  induction indices generalizing ptr with
  | nil => exact own_finish (by simpa using code.sub 0 8 (by decide))
  | cons i rest ih =>
    have words : Window borrow.protected ptr (8 * (rest.length + 1)) := region
    have head := words.head
    have tail := words.tail
    intro e hit
    simp only [scanTrace, List.mem_append, compareTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (rfl | rfl | rfl) | hit
    · exact own_read (by simpa using code.sub 0 4 (by decide)) head
    · exact own_empty (code.sub 4 4 (by decide))
    · exact own_empty (code.sub 8 4 (by decide))
    by_cases valid : indexValue i < cellsPerExtendedBlob
    · simp only [valid, decide_true, if_true, List.mem_append, latchTrace,
        List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with (rfl | rfl) | hit
      · exact own_empty (code.sub 12 4 (by decide))
      · simpa only [BitVec.add_assoc] using (own_empty (code.sub 16 4 (by decide)) :
          CallAccess borrow (observedAccessEvent (observation (pc + 16) _ sp)))
      cases rest with
      | nil => exact own_finish (code.sub 20 8 (by decide)) e hit
      | cons j js => exact ih (ptr + 8) tail e (by simpa using hit)
    · simp only [valid, decide_false, Bool.false_eq_true, if_false] at hit
      exact own_finish (code.sub 28 8 (by decide)) e hit

private theorem call_accesses {base : Address} (call : Invocation base)
    (events : List InstructionObservation) {out : Arm64.State}
    (run : Replay (image base) call.cpu (pointerCode (publicInput call.cpu)) events out) :
    Owns (scope base call.cpu) events := by
  let s := call.cpu
  let borrow := scope base s
  have code : Window borrow.protected base 44 := fun j h =>
    .inl (.inl (caller_region_contains_offset _ call.codeValid j h))
  have count : Window borrow.protected (s.readReg64 .x1) 8 := fun j h =>
    .inl (.inr (.inl (caller_region_contains_offset _ call.countValid j h)))
  have data : Window borrow.protected (s.readReg64 .x0) (8 * (publicInput s).length) := by
    rw [show (publicInput s).length = inputCount s by simp [publicInput, inputs_length]]
    exact fun j h => .inl (.inr (.inr (caller_region_contains_offset _ call.extent j h)))
  have trace := pointer_observes s (count_read call) (reads_all call)
  change observations (pointerCode (publicInput s)) s =
    observation s.pc (s.pc + 4) s.sp [⟨false, s.readReg64 .x1, 8⟩] ::
      invocationTrace (s.pc + 4) s.sp (s.readReg64 .x0) (s.readReg64 .lr) (publicInput s) at trace
  rw [replay_observations run]
  change Owns borrow (observations (pointerCode (publicInput s)) s)
  rw [trace, show s.pc = base from call.pc]
  intro e hit
  rcases List.mem_cons.mp hit with rfl | hit
  · exact own_read (by simpa using code.sub 0 4 (by decide)) count
  simp only [invocationTrace, List.mem_cons] at hit
  rcases hit with rfl | hit
  · exact own_empty (code.sub 4 4 (by decide))
  cases empty : (publicInput s).isEmpty
  · apply own_scan (pc := base + 8) (sp := s.sp) (link := s.readReg64 .lr)
      (code.sub 8 36 (by decide)) (publicInput s) _ data e
    simpa only [empty, Bool.false_eq_true, if_false, BitVec.add_assoc] using hit
  · have none := List.isEmpty_iff.mp empty
    rw [none] at hit
    exact own_finish (code.sub 28 8 (by decide)) e (by simpa [scanTrace, BitVec.add_assoc] using hit)

private theorem replay_scheduled {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay image s code obs out)
    (allowed : code.all localInstruction = true) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual)
    (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, ScheduledExecution image env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out i tail obs running _ fetched rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    let advanced := env.advance tick actual
    have access := owned _ List.mem_cons_self
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : image.fetchMem advanced.mem advanced.pc = some i := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected i s := by
      intro a present j hj
      cases w : a.write
      · exact access.1 _ (.inr ⟨a, present, w, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, w, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      local_interleaving scope.protected i allowed.1 s advanced
        advancedCPU advancedCells protect rest.running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections i s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih allowed.2
      (fun e member => owned e (List.mem_cons_of_mem _ member)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed.1 nextRunning nextFetch globals safe later, regs, memory⟩


theorem run_call {base : Address} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay (image base) call.cpu (pointerCode (publicInput call.cpu)) events serial ∧
      ScheduledExecution (image base) env 0 call.cpu events out ∧ events.length ≤ 5 * inputCount call.cpu + 4 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scope base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  let serial := runDecoded (pointerCode (publicInput s)) s
  obtain ⟨events, replay, effect, regs⟩ := pointer_native s call.pc
    call.loaded call.live (count_read call) (reads_all call)
  have allowed := invocation_local (publicInput s)
  have owned := call_accesses call events replay
  obtain ⟨out, ran, cpu, memory⟩ := replay_scheduled replay allowed env owned 0 s rfl (fun _ _ => rfl)
  have count : events.length ≤ 5 * inputCount s + 4 := by
    rw [replay.event_count]
    have h := invocation_bound (publicInput s)
    change (invocationCode (publicInput s)).length + 1 ≤ 5 * inputCount s + 4
    rw [show inputCount s = (publicInput s).length by simp [publicInput, inputs_length]]
    omega
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  refine ⟨serial, out, events, replay, ran, count,
    ⟨(register .x0).trans (effect.value.trans (congrArg (BitVec.ofNat 64)
        (check_number_upstream (publicInput s)))) ,
      (congrArg Arm64.State.pc cpu).symm.trans effect.returnTo,
      (congrArg Arm64.State.status cpu).symm.trans (effect.running.trans call.live),
      (congrArg Arm64.State.sp cpu).symm.trans effect.stack,
      ⟨fun r h => (register _).trans (regs.regs r h),
        (congrArg Arm64.State.vregs cpu).symm.trans regs.vectors,
        (congrArg Arm64.State.fpsr cpu).symm.trans regs.fpsr,
        (congrArg Arm64.State.tpidrEl0 cpu).symm.trans regs.threadPointer⟩,
      ?_⟩, owned⟩
  intro p owner
  exact (memory p owner).symm.trans (congrArg (·.cells p) effect.memory)

/-- Preserve arbitrary incoming FPCR at each actual scalar retirement.
    Memory interference is modeled on the upstream CPU projection. -/
inductive FramedExecution (program : Arm64.Program) {borrow : BorrowScope}
    (env : BorrowEnvironment borrow (fun _ => True)) :
    Nat → Crypto.ARM64.CallFrame.State → List InstructionObservation →
      Crypto.ARM64.CallFrame.State → Prop where
  | nil (tick : Nat) (s : Crypto.ARM64.CallFrame.State) : FramedExecution program env tick s [] s
  | step {tick : Nat} {s out : Crypto.ARM64.CallFrame.State} {op : Arm64.Instr}
      {rest : List InstructionObservation}
      (allowed : localInstruction op = true)
      (running : (env.advance tick s.cpu).status = .Running)
      (fetched : program.fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick s.cpu)) =
        GlobalTail (env.advance tick s.cpu))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu)))
        (env.event tick s.cpu))
      (tail : FramedExecution program env (tick + 1)
        ⟨Crypto.ChaCha20.ARM64.execute op (env.advance tick s.cpu), s.fpcr⟩ rest out) :
      FramedExecution program env tick s (instructionObservation op (env.advance tick s.cpu) :: rest) out

theorem lift_schedule {program : Arm64.Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat}
    {start out : Arm64.State} {events : List InstructionObservation}
    (run : ScheduledExecution program env tick start events out) (fpcr : BitVec 32) :
    FramedExecution program env tick ⟨start, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

def specification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := fun base => Invocation base × BitVec 32
  Environment := fun call => call.1.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.1.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := Result c.1 out.cpu ∧ out.fpcr = c.2
  stepBound call := 5 * inputCount call.1.cpu + 4
  scheduled := fun {base} call env events out =>
    FramedExecution (image base) env 0 ⟨call.1.cpu, call.2⟩ events out
  costed := fun {base} call env profile events out cost =>
    FramedExecution (image base) env 0 ⟨call.1.cpu, call.2⟩ events out ∧ cost = profile.traceCost events
  samePublic a b := a.1.cpu.sp = b.1.cpu.sp ∧ a.1.cpu.readReg64 .x0 = b.1.cpu.readReg64 .x0 ∧
    a.1.cpu.readReg64 .lr = b.1.cpu.readReg64 .lr ∧ a.1.cpu.readReg64 .x1 = b.1.cpu.readReg64 .x1 ∧
    publicInput a.1.cpu = publicInput b.1.cpu

namespace kzg_check_cell_indices

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) (fun run => run.1)
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, access⟩ := run_call call.1 env
    exact ⟨⟨out, call.2⟩, events, lift_schedule ran call.2, bound, ⟨result, rfl⟩, fun e hit a selected =>
      (List.mem_singleton.mp selected).symm ▸ access e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a.1 envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b.1 envB
    have traces : eventsA = eventsB := by
      rw [replay_observations replayA, replay_observations replayB]
      have left := pointer_observes a.1.cpu (count_read a.1) (reads_all a.1)
      have right := pointer_observes b.1.cpu (count_read b.1) (reads_all b.1)
      change observations (pointerCode (publicInput a.1.cpu)) a.1.cpu = _ at left
      change observations (pointerCode (publicInput b.1.cpu)) b.1.cpu = _ at right
      rw [left, right, a.1.pc, b.1.pc]
      rw [same.1, same.2.1, same.2.2.1, same.2.2.2.1,
        show inputs a.1.cpu.mem.read64 (b.1.cpu.readReg64 .x0) (loadedCount a.1.cpu).toNat =
          inputs b.1.cpu.mem.read64 (b.1.cpu.readReg64 .x0) (loadedCount b.1.cpu).toNat from
          by simpa only [publicInput, inputCount, same.2.1] using same.2.2.2.2]
    rw [← traces] at runB
    exact ⟨⟨outA, a.2⟩, ⟨outB, b.2⟩, eventsA, profile.traceCost eventsA,
      ⟨lift_schedule runA a.2, rfl⟩, ⟨lift_schedule runB b.2, rfl⟩⟩

end kzg_check_cell_indices
end Crypto.KzgCellIndices.ARM64
