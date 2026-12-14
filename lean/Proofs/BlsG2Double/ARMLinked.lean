import Proofs.Poly1305.ARM64Linked
import Proofs.BlsG2Double.ARMCode
import Proofs.BlsFp2MulStandard.ARMTrace
import Proofs.BlsFp2SquareStandard.ARMLinked
import Proofs.BlsFp2AddStandard.ARMLinked
import Proofs.BlsFp2SubStandard.ARMLinked

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Double.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_permissions local_accesses
  local_interleaving routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)


/-- The wrapper, its quadratic-extension leaf calls, and square's nested scalar calls. -/
inductive Image where
  | wrapper | add | sub | square | mul | squareAdd | squareSub | squareMul

def squareBase (base : Word) : Word := base + BitVec.ofInt 64 arm64SquareDelta

def addBase (base : Word) : Word := base + BitVec.ofInt 64 arm64AddDelta

def subBase (base : Word) : Word := base + BitVec.ofInt 64 arm64SubDelta

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => routineImage arm64Instructions base
  | .add => Crypto.BlsFp2AddStandard.ARM64.wrapper (addBase base)
  | .sub => Crypto.BlsFp2SubStandard.ARM64.wrapper (subBase base)
  | .square => Crypto.BlsFp2SquareStandard.ARM64.Image.program .wrapper (squareBase base)
  | .mul => Crypto.BlsFp2MulStandard.ARM64.image (base + BitVec.ofInt 64 arm64MulDelta)
  | .squareAdd => Crypto.BlsFp2SquareStandard.ARM64.Image.program .addition (squareBase base)
  | .squareSub => Crypto.BlsFp2SquareStandard.ARM64.Image.program .subtract (squareBase base)
  | .squareMul => Crypto.BlsFp2SquareStandard.ARM64.Image.program .multiply (squareBase base)

def Image.ofCallee : Callee → Image
  | .add => .add
  | .sub => .sub
  | .square => .square
  | .mul => .mul

def Image.ofSquare : Crypto.BlsFp2SquareStandard.ARM64.Image → Image
  | .wrapper => .square
  | .addition => .squareAdd
  | .subtract => .squareSub
  | .multiply => .squareMul

inductive NativeOperation : Arm64.Instr → Prop where
  | localStep {op : Arm64.Instr} (allowed : localInstruction op = true) : NativeOperation op
  | call (displacement : Word) : NativeOperation (.bl displacement)
  | selectLoop : NativeOperation selectBack
  | pure {op : Arm64.Instr} (effect : Crypto.ARM64.Linked.PureOperation op) : NativeOperation op

inductive LinkedExecution (base : Word) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : LinkedExecution base s [] s
  | step {s out : Arm64.State} {op : Arm64.Instr} {routine : Image} {events : List InstructionObservation}
      (allowed : NativeOperation op) (running : s.status = .Running)
      (site : (routine.program base).fetch s.pc = some op)
      (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
      (rest : LinkedExecution base (execute op s) events out) :
      LinkedExecution base s (instructionObservation op s :: events) out

theorem LinkedExecution.append {base : Word} {s t out : Arm64.State} {first last : List InstructionObservation}
    (one : LinkedExecution base s first t) (other : LinkedExecution base t last out) :
    LinkedExecution base s (first ++ last) out := by
  induction one with
  | nil => exact other
  | step allowed running site fetched _ ih => exact .step allowed running site fetched (ih other)

theorem LinkedExecution.first_running {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) : s.status = .Running := by
  cases run <;> assumption

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State} {ops : List Arm64.Instr}
    {visited : List InstructionObservation} (run : Replay (routine.program base) s ops visited t)
    (allowed : ops.all localInstruction = true) : LinkedExecution base s visited t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live site fetch _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (.localStep allowed.1) live site fetch (ih allowed.2)

theorem lift_child {Child : Type} {base : Word} {images : Child → Arm64.Program}
    (map : Child → Image) (mapped : ∀ segment, (map segment).program base = images segment)
    {start out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.ARM64.Linked.LinkedExecution images start events out) :
    LinkedExecution base start events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before out instruction image events allowed running site fetched rest ih =>
    cases allowed with
    | localStep valid =>
      exact .step (routine := map image) (.localStep valid) running
        (by rw [mapped]; exact site) (by rw [mapped]; exact fetched) ih
    | call displacement =>
      exact .step (routine := map image) (.call displacement) running
        (by rw [mapped]; exact site) (by rw [mapped]; exact fetched) ih
    | pure effect =>
      exact .step (routine := map image) (.pure effect) running
        (by rw [mapped]; exact site) (by rw [mapped]; exact fetched) ih

theorem lift_square {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.BlsFp2SquareStandard.ARM64.Path (squareBase base) start events out) :
    LinkedExecution base start events out :=
  lift_child Image.ofSquare (by intro image; cases image <;> rfl) path

theorem lift_add {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.BlsFp2AddStandard.ARM64.Path (addBase base) start events out) :
    LinkedExecution base start events out :=
  lift_child (fun segment => match segment with | .wrapper => .add | .scalar => .squareAdd)
    (by
      intro segment
      cases segment with
      | wrapper => rfl
      | scalar =>
        change Crypto.BlsFpAdd.ARM64.Standard.program
            (squareBase base + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64AddDelta) =
          Crypto.BlsFpAdd.ARM64.Standard.program (Crypto.BlsFp2AddStandard.ARM64.scalarBase (addBase base))
        apply congrArg Crypto.BlsFpAdd.ARM64.Standard.program
        simp only [squareBase, addBase, Crypto.BlsFp2AddStandard.ARM64.scalarBase, BitVec.add_assoc]
        rfl) path

theorem lift_sub {base : Word} {start out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.BlsFp2SubStandard.ARM64.Path (subBase base) start events out) :
    LinkedExecution base start events out :=
  lift_child (fun segment => match segment with | .wrapper => .sub | .scalar => .squareSub)
    (by
      intro segment
      cases segment with
      | wrapper => rfl
      | scalar =>
        change Crypto.BlsFpSub.ARM64.Standard.program
            (squareBase base + BitVec.ofInt 64 Crypto.BlsFp2SquareStandard.Image.arm64SubDelta) =
          Crypto.BlsFpSub.ARM64.Standard.program (Crypto.BlsFp2SubStandard.ARM64.scalarBase (subBase base))
        apply congrArg Crypto.BlsFpSub.ARM64.Standard.program
        simp only [squareBase, subBase, Crypto.BlsFp2SubStandard.ARM64.scalarBase, BitVec.add_assoc]
        rfl) path

private theorem fetched_call {base : Word} {s : Arm64.State} {site : Nat} {d : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site) (fits : site < 2 ^ 64) (live : s.status = .Running)
    (loaded : (Image.wrapper.program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) site = some (.bl d)) :
    LinkedExecution base s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (Image.wrapper.program base).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = site := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((Image.wrapper.program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact .step (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

theorem linked_call {base : Word} {s : Arm64.State} {stage : Stage} {offset : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (bounded : offset < 2^64)
    (live : s.status = .Running) (loaded : (Image.wrapper.program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt program offset = some (call stage offset)) :
    LinkedExecution base s [instructionObservation (call stage offset) s] (execute (call stage offset) s) := by
  exact fetched_call pc bounded live loaded decode

theorem loop_execute (s : Arm64.State) :
    execute selectBack s = if s.readReg64 .x14 = 0#64 then s.advancePC
      else s.setPC (s.pc + 18446744073709551592#64) := by
  have value : s.readReg .W64 .x14 = s.readReg64 .x14 := rfl
  simp [execute, selectBack, Arm64.execInstWithSvc, value]

theorem loop_memory (s : Arm64.State) : (execute selectBack s).mem = s.mem := by
  rw [loop_execute]
  by_cases h : s.readReg64 .x14 = 0#64
  · rw [if_pos h]
    rfl
  · rw [if_neg h]
    exact mem_set_pc s _

private theorem globals_set_pc (s : Arm64.State) (addr : Word) :
    GlobalTail (s.setPC addr) = GlobalTail s := by cases s; rfl

private theorem loop_global (s : Arm64.State) : GlobalTail (execute selectBack s) = GlobalTail s := by
  rw [loop_execute]
  by_cases h : s.readReg64 .x14 = 0#64
  · rw [if_pos h]
    rfl
  · rw [if_neg h]
    exact globals_set_pc s _

def imageAt (base : Word) (image : Image) : Arm64.Program := image.program base

theorem LinkedExecution.native {base : Word} {s out : Arm64.State} {obs : List InstructionObservation}
    (walk : LinkedExecution base s obs out) : Crypto.ARM64.Linked.LinkedExecution (imageAt base) s obs out := by
  induction walk with
  | nil s live => exact .nil s live
  | @step _ _ op routine _ allowed running site fetched _ ih =>
    refine Crypto.ARM64.Linked.LinkedExecution.step (imageAt := imageAt base) (routine := routine) (op := op) ?_ running site fetched ih
    cases allowed with
    | localStep allowed => exact .localStep allowed
    | call displacement => exact .call displacement
    | pure effect => exact .pure effect
    | selectLoop =>
      apply Crypto.ARM64.Linked.Operation.pure
      refine ⟨?_, loop_memory, ?_, loop_global⟩
      · intro state; simp [selectBack, dataAccesses]
      · intro state
        rw [loop_execute, loop_execute, projection_read64]
        by_cases zero : state.readReg64 .x14 = 0#64
        · rw [if_pos zero, if_pos zero]; cases state; rfl
        · rw [if_neg zero, if_neg zero]; cases state; rfl

theorem operation_permissions {op : Arm64.Instr} (admitted : NativeOperation op) (s : Arm64.State)
    (p : Word) : (execute op s).mem.perm p = s.mem.perm p := by
  cases admitted with
  | localStep localOp => exact local_permissions _ localOp s p
  | call => rfl
  | selectLoop => rw [loop_memory]
  | pure effect => rw [effect.keepsMemory]

private theorem operation_accesses {op : Arm64.Instr} (admitted : NativeOperation op) (s : Arm64.State)
    (live : (execute op s).status = .Running) : ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases admitted with
  | localStep localOp => exact local_accesses _ s localOp live
  | call => simp [dataAccesses]
  | selectLoop => simp [selectBack, dataAccesses]
  | pure effect => simp [effect.noAccess]

private theorem call_projection (s : Arm64.State) (d : Word) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem loop_projection (s : Arm64.State) :
    CPUProjection (execute selectBack s) = execute selectBack (CPUProjection s) := by
  rw [loop_execute, loop_execute, projection_read64]
  by_cases h : s.readReg64 .x14 = 0#64
  · rw [if_pos h, if_pos h]
    cases s
    rfl
  · rw [if_neg h, if_neg h]
    cases s
    rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : NativeOperation op) (protectedRegion : Word → Prop)
    (s t : Arm64.State) (cpu : CPUProjection s = CPUProjection t) (memory : SameCellsOn protectedRegion s.mem t.mem)
    (accesses : ProtectedAccesses protectedRegion op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn protectedRegion (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases admitted with
  | localStep allowed => exact local_interleaving protectedRegion _ allowed s t cpu memory accesses live
  | call d =>
    refine ⟨?_, memory, rfl⟩
    rw [call_projection, call_projection, cpu]

  | pure effect =>
    refine ⟨?_, by simpa only [effect.keepsMemory] using memory, effect.keepsPlatform t⟩
    rw [effect.projects, effect.projects, cpu]
  | selectLoop =>
    refine ⟨?_, by simpa only [loop_memory] using memory, loop_global t⟩
    rw [loop_projection, loop_projection, cpu]

private theorem observation_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {op : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : NativeOperation op)
    (fetched : program.fetchMem s.mem s.pc = some op)
    (running : (execute op s).status = .Running) :
    CallAccess scope (observedAccessEvent (instructionObservation op s)) := by
  have executable := fetchMem_some_canExec program s.mem s.pc op fetched
  have touch := operation_accesses allowed s running
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro addr (⟨k, hk, rfl⟩ | ⟨a, present, read, k, hk, rfl⟩)
    · exact g.execute _ ((allPerm_true_iff s.mem (·.x) s.pc 4).mp executable k hk)
    · have granted := touch a present
      simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
        Bool.and_eq_true] at granted
      exact g.read _ ((allPerm_true_iff s.mem (·.r) a.address a.bytes).mp granted.1 k hk)
  · rintro addr ⟨a, present, write, k, hk, rfl⟩
    have granted := touch a present
    simp only [DataAccess.Allowed, write, if_true] at granted
    exact g.write _ ((allPerm_true_iff s.mem (fun p => p.w && !p.x) a.address a.bytes).mp granted k hk)

theorem LinkedExecution.borrowed_accesses {base : Word} {scope : BorrowScope} {s out : Arm64.State}
    {obs : List InstructionObservation} (run : LinkedExecution base s obs out) (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | step allowed _ _ fetched rest ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | hit
    · exact observation_permission g allowed fetched rest.first_running
    · exact ih (g.transport (operation_permissions allowed _)) _ hit

inductive LinkedSchedule (base : Word) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (tick : Nat) (s : Arm64.State) : LinkedSchedule base env tick s [] s
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr} {routine : Image} {rest : List InstructionObservation}
      (allowed : NativeOperation op)
      (running : (env.advance tick s).status = .Running)
      (site : (routine.program base).fetch (env.advance tick s).pc = some op)
      (fetched : (routine.program base).fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : LinkedSchedule base env (tick + 1) (execute op (env.advance tick s)) rest out) :
      LinkedSchedule base env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem LinkedExecution.scheduled {base : Word} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : LinkedExecution base s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (g : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, LinkedSchedule base env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := observation_permission g allowed fetched rest.first_running
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (routine.program base).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect rest.first_running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih (g.transport (operation_permissions allowed s)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

end Crypto.BlsG2Double.ARM64
