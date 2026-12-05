import Proofs.Poly1305.ARM64Linked
import Proofs.BlsFp6Mul.ARMAddSubStage
import Proofs.BlsFp12MulLine.ARMFragments
import Proofs.BlsFp6Mul.ARMLeafMul
import Proofs.BlsFp2Mul.ARMTraceExact
import Proofs.BlsFp2MulNr.ARMEqual
import Proofs.BlsFp6MulV.ARMTrace
import Proofs.BlsFp6Add.ARMEqual
import Proofs.BlsFp6Sub.ARMEqual

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay localInstruction local_permissions local_accesses
  local_interleaving routineImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)

/-- The wrapper and all linked code reached by the mixed Fp2 and Fp6 call sequence. -/
inductive Image where
  | wrapper | multiply2 | add2 | subtract2 | add6 | subtract6
  | twist2 (which : BlsFp2MulNr.ARM64.Image)
  | rotate6 (which : BlsFp6MulV.ARM64.Image)

def Image.program (image : Image) (base : Word) : Arm64.Program :=
  match image with
  | .wrapper => routineImage arm64Instructions base
  | .multiply2 => BlsFp2Mul.ARM64.image (base + BitVec.ofInt 64 arm64Mul2Delta)
  | .add2 => BlsFp2Add.ARM64.program (base + BitVec.ofInt 64 arm64Add2Delta)
  | .subtract2 => BlsFp2Sub.ARM64.program (base + BitVec.ofInt 64 arm64Sub2Delta)
  | .twist2 i => i.program (base + BitVec.ofInt 64 arm64Twist2Delta)
  | .add6 => BlsFp6Add.ARM64.program (base + BitVec.ofInt 64 arm64Add6Delta)
  | .subtract6 => BlsFp6Sub.ARM64.program (base + BitVec.ofInt 64 arm64Sub6Delta)
  | .rotate6 i => i.program (base + BitVec.ofInt 64 arm64Rotate6Delta)

def Image.ofCallee : Callee → Image
  | .multiply2 => .multiply2
  | .add2 => .add2
  | .subtract2 => .subtract2
  | .twist2 => .twist2 .wrapper
  | .add6 => .add6
  | .subtract6 => .subtract6
  | .rotate6 => .rotate6 .wrapper

inductive LinkedExecution (base : Word) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : LinkedExecution base s [] s
  | step {s out : Arm64.State} {op : Arm64.Instr} {routine : Image} {events : List InstructionObservation}
      (allowed : LinkedOperation op) (running : s.status = .Running)
      (site : (routine.program base).fetch s.pc = some op)
      (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
      (rest : LinkedExecution base (execute op s) events out) :
      LinkedExecution base s (instructionObservation op s :: events) out

theorem lift_twist {base pc : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (located : pc = base + BitVec.ofInt 64 arm64Twist2Delta)
    (run : BlsFp2MulNr.ARM64.LinkedExecution pc s events t) : LinkedExecution base s events t := by
  subst pc
  induction run with
  | nil s live => exact .nil s live
  | @step s out op image e allowed live site fetched _ ih =>
    exact .step (routine := .twist2 image) allowed live site fetched ih

theorem lift_rotate {base pc : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (located : pc = base + BitVec.ofInt 64 arm64Rotate6Delta)
    (run : BlsFp6MulV.ARM64.LinkedExecution pc s events t) : LinkedExecution base s events t := by
  subst pc
  induction run with
  | nil s live => exact .nil s live
  | @step s out op image e allowed live site fetched _ ih =>
    exact .step (routine := .rotate6 image) allowed live site fetched ih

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

theorem fetched_call {base : Word} {s : Arm64.State} {site : Nat} {d : Word}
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

private theorem operation_permissions {op : Arm64.Instr} (admitted : LinkedOperation op) (s : Arm64.State)
    (p : Word) : (execute op s).mem.perm p = s.mem.perm p := by
  cases admitted with
  | localStep localOp => exact local_permissions _ localOp s p
  | call => rfl

private theorem operation_accesses {op : Arm64.Instr} (admitted : LinkedOperation op) (s : Arm64.State)
    (live : (execute op s).status = .Running) : ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases admitted with
  | localStep localOp => exact local_accesses _ s localOp live
  | call => simp [dataAccesses]

private theorem call_projection (s : Arm64.State) (d : Word) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : LinkedOperation op) (protectedRegion : Word → Prop)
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

private theorem observation_permission {program : Arm64.Program} {scope : BorrowScope} {s : Arm64.State}
    {op : Arm64.Instr} (g : ScopedPermissions scope s.mem) (allowed : LinkedOperation op)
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
      (allowed : LinkedOperation op)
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

end Crypto.BlsFp12MulLine.ARM64
