import Proofs.BlsFp12Frobenius.ARMInvocation
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay localInstruction local_permissions local_accesses
  local_interleaving local_codeLoaded routineImage checkStraightLine decodeAt callerLeave)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions fetch_same_cells)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)

def platformRegister (r : Nat) : Bool := r == 18

def PlatformFrame (s t : Arm64.State) : Prop := RegisterFrame platformRegister s t


inductive LinkedExecution (base : Word) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : LinkedExecution base s [] s
  | step {s out : Arm64.State} {op : Arm64.Instr} {routine : Image} {events : List InstructionObservation}
      (allowed : LinkedOperation op) (running : s.status = .Running)
      (site : (routine.program base).fetch s.pc = some op)
      (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
      (platform : PlatformFrame s (execute op s))
      (rest : LinkedExecution base (execute op s) events out) :
      LinkedExecution base s (instructionObservation op s :: events) out

theorem LinkedExecution.append {base : Word} {s t out : Arm64.State} {first last : List InstructionObservation}
    (one : LinkedExecution base s first t) (other : LinkedExecution base t last out) :
    LinkedExecution base s (first ++ last) out := by
  induction one with
  | nil => exact other
  | step allowed running site fetched frame _ ih => exact .step allowed running site fetched frame (ih other)

theorem LinkedExecution.first_running {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) : s.status = .Running := by
  cases run <;> assumption

theorem replay_linked {base : Word} {routine : Image} {s t : Arm64.State} {ops : List Arm64.Instr}
    {visited : List InstructionObservation} (run : Replay (routine.program base) s ops visited t)
    (allowed : ops.all localInstruction = true)
    (kept : ops.all (preservesRegisters platformRegister) = true) : LinkedExecution base s visited t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live site fetch _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed kept
    exact .step (.localStep allowed.1) live site fetch (instruction_register_frame _ _ _ kept.1) (ih allowed.2 kept.2)

theorem LinkedExecution.platform_frame {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t) : PlatformFrame s t := by
  induction path with
  | nil => exact RegisterFrame.refl _ _
  | step _ _ _ _ frame _ ih => exact frame.trans ih


def fragmentsShape : Bool :=
  checkStraightLine (routineImage arm64Instructions) 0 capture &&
    checkStraightLine (routineImage arm64Instructions) 48 (addresses ++ copy ++ readyNegate) &&
    decide (decodeAt (routineImage arm64Instructions) arm64NegateOffset = some callNegate) &&
    checkStraightLine (routineImage arm64Instructions) 108 readyMultiply &&
    decide (decodeAt (routineImage arm64Instructions) arm64MultiplyOffset = some callMultiply) &&
    checkStraightLine (routineImage arm64Instructions) 128 count &&
    checkStraightLine (routineImage arm64Instructions) 140 (callerLeave 96)

theorem fragments : fragmentsShape = true := by decide +kernel

theorem LinkedExecution.permissions {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t) (p : Word) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step allowed _ _ _ _ _ ih =>
    apply ih.trans
    cases allowed with
    | localStep localOp => exact local_permissions _ localOp _ p
    | call => rfl

theorem LinkedExecution.keeps_read {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat)
    (read : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep valid => exact Crypto.Poly1305.ARM64.local_keeps_read _ valid _ _ _ read
    | call d => rwa [Crypto.Poly1305.ARM64.call_state]

theorem LinkedExecution.keeps_write {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat)
    (write : s.mem.canWrite p n = true) : t.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  apply (allPerm_true_iff t.mem (fun p => p.w && !p.x) p n).mpr
  intro k held
  rw [path.permissions]
  exact (allPerm_true_iff s.mem (fun p => p.w && !p.x) p n).mp write k held


theorem LinkedExecution.loaded {base : Word} {s t : Arm64.State} {events}
    (path : LinkedExecution base s events t)
    (old : ∀ image : Image, (image.program base).CodeLoaded s.mem) :
    ∀ image : Image, (image.program base).CodeLoaded t.mem := by
  induction path with
  | nil => exact old
  | step allowed _ _ _ _ _ ih =>
    apply ih
    intro image
    cases allowed with
    | localStep localOp => exact local_codeLoaded _ localOp _ (old image)
    | call d => rw [Crypto.Poly1305.ARM64.call_state]; exact old image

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
  have platform : PlatformFrame s (execute (.bl d) s) := by
    rw [Crypto.Poly1305.ARM64.call_state]
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r keep
    have onlyRegister : r = 18#5 := by
      apply BitVec.eq_of_toNat_eq
      exact beq_iff_eq.mp keep
    subst r
    simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact .step (.call _) live declared (loaded_fetch_of_fetch loaded declared) platform (.nil _ after)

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
  | step allowed _ _ fetched _ rest ih =>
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
  | @step s out op routine obs allowed running site fetched _ rest ih =>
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

end Crypto.BlsFp12Frobenius.ARM64
