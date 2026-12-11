import Proofs.Ed25519PointEncode.ARM64WrapperTrace

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation LinkedExecution)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.Poly1305.ARM64 (local_interleaving)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.ChaCha20.ARM64 (execute)

private theorem callProjection (s : State) (disp : Word) :
    CPUProjection (execute (.bl disp) s) = execute (.bl disp) (CPUProjection s) := by
  cases s
  rfl

private theorem advanceSimulates {op : Instr} (allowed : Operation op) (footprint : Word → Prop)
    (s t : State) (cpu : CPUProjection s = CPUProjection t) (memory : SameCellsOn footprint s.mem t.mem)
    (accesses : ProtectedAccesses footprint op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn footprint (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases allowed with
  | localStep check => exact local_interleaving footprint _ check s t cpu memory accesses live
  | call disp =>
    refine ⟨?_, memory, rfl⟩
    rw [callProjection, callProjection, cpu]
  | pure effect =>
    refine ⟨?_, ?_, effect.keepsPlatform t⟩
    · rw [effect.projects, effect.projects, cpu]
    · rwa [effect.keepsMemory, effect.keepsMemory]

private theorem accessesOn {scope : BorrowScope} {op : Instr} {s : State}
    (access : CallAccess scope (observedAccessEvent (instructionObservation op s))) :
    ProtectedAccesses scope.protected op s := by
  intro a present j hj
  cases write : a.write
  · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
  · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)

theorem NativePath.fromSerial {base : Word} {Image : Type} {programs : Image → Program}
    {scope : BorrowScope} {s out : State} {seen : List InstructionObservation}
    (programsBound : ∀ i, Executable base (programs i))
    (run : LinkedExecution programs s seen out)
    (owned : ∀ e ∈ seen, CallAccess scope (observedAccessEvent e)) (tick : Nat) :
    NativePath base (stationary scope) tick s seen out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | @step s out op kind rest allowed live site fetched trace ih =>
    have access := owned _ List.mem_cons_self
    have localStep := advanceSimulates allowed scope.protected s s rfl (fun _ _ => rfl)
      (accessesOn access) trace.first_running
    have safe := borrow_accesses_race_free scope _ _ access ((stationary scope).accesses tick s trivial)
    exact .step (programsBound kind) allowed (scalarOfFetch (programsBound kind).scalar site) live fetched localStep.2.2 safe
      (ih (fun e h => owned e (List.mem_cons_of_mem _ h)) (tick + 1))

private theorem stationaryLive {base : Word} {scope : BorrowScope} {tick : Nat} {s out : State}
    {seen : List InstructionObservation} (run : NativePath base (stationary scope) tick s seen out)
    (done : out.status = .Running) : s.status = .Running := by
  cases run
  · exact done
  · assumption

theorem NativePath.rebase {base : Word} {scope : BorrowScope} {serialTick tick : Nat} {s out : State}
    {seen : List InstructionObservation} (run : NativePath base (stationary scope) serialTick s seen out)
    (finalRunning : out.status = .Running)
    (owned : ∀ e ∈ seen, CallAccess scope (observedAccessEvent e))
    (env : BorrowEnvironment scope (fun _ => True)) (actual : State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, NativePath base env tick actual seen actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing actual tick with
  | nil => exact ⟨actual, .nil _ _, cpu, cells⟩
  | @step n s out op program events selected form scalar live fetched _ _ tail ih =>
    simp only [stationary] at live fetched owned ⊢
    let advanced := env.advance tick actual
    have access := owned _ List.mem_cons_self
    have cpu' : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have cells' : SameCellsOn scope.protected s.mem advanced.mem :=
      fun p h => (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg State.pc cpu').symm
    have fetch : program.fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (cells' _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    obtain ⟨afterCPU, afterMem, global⟩ := advanceSimulates form scope.protected s advanced cpu' cells'
      (accessesOn access) (stationaryLive tail finalRunning)
    have running : advanced.status = .Running := (congrArg State.status cpu').symm.trans live
    have observations := observation_of_cpu_projections op s advanced cpu' afterCPU
    have safe := borrow_accesses_race_free scope _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨finished, later, registers, memory⟩ := ih finalRunning
      (fun e h => owned e (List.mem_cons_of_mem _ h)) (actual := execute op advanced) (tick := tick + 1) afterCPU afterMem
    rw [observations]
    exact ⟨finished, .step selected form scalar running fetch global safe later, registers, memory⟩

end Crypto.Ed25519.PointEncode.ARM64
