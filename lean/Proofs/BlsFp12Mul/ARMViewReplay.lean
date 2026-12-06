import Proofs.BlsFp12Mul.ARMView
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction local_cases extraScalar local_accesses)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read32 restricted_exec)
open Crypto.Poly1305 (Word)

private theorem actual_fetch {sc : BorrowScope} {program : Arm64.Program} {s : Arm64.State} {op : Arm64.Instr}
    (small : program.fetchMem (view sc s).mem (view sc s).pc = some op) :
    program.fetchMem s.mem s.pc = some op := by
  rw [view_mem, view_pc] at small
  have exec := fetchMem_some_canExec program (restrictMem sc s.mem) s.pc op small
  have inspect := (allPerm_true_iff _ _ _ _).mp exec
  have equal := restricted_exec (m := s.mem) (fun i hi => (view_scoped sc s.mem).execute _ (inspect i hi))
  simpa only [Arm64.Program.fetchMem, equal, restricted_read32] using small

private theorem store_outside (m : Arm64.Memory) (p a : Word) (w : Arm64.MemWidth) (v : Word)
    (away : ∀ i < w.bytes, a + BitVec.ofNat 64 i ≠ p) :
    (m.writeSized w a v).cells p = m.cells p := by
  have delta : w.bytes ≤ (p - a).toNat := by
    by_contra! small
    exact away (p - a).toNat small (address_reconstruct a p)
  cases w
  case B8 =>
    exact cells_write8_outside _ _ _ _ (fun h => away 0 (by decide) (by simpa using h.symm))
  case H16 =>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16]
    rw [cells_write8_outside, cells_write8_outside]
    · intro h; exact away 0 (by decide) (by simpa using h.symm)
    · intro h; exact away 1 (by decide) h.symm
  case W32 => exact write32_cells_outside _ _ _ _ delta
  case X64 => exact write64_cells_outside _ _ _ _ delta

private def WritesInside (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State) : Prop :=
  ∀ a ∈ dataAccesses op s, a.write = true →
    ∀ i < a.bytes, sc.exclusive (a.address + BitVec.ofNat 64 i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
private theorem operation_frame (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (allowed : LinkedOperation op) (bounded : WritesInside sc op s) (p : Word) (outside : ¬sc.exclusive p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | localStep localOp =>
    have pure (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
        (execute i s).mem.cells p = s.mem.cells p := by
      have same := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
      simpa only [locality_setMem_self, locality_mem_setMem] using congrArg (fun m : Arm64.Memory => m.cells p) same
    have avoid {a : Word} {n : Nat} {i : Arm64.Instr}
        (inside : WritesInside sc i s) (used : (⟨true, a, n⟩ : DataAccess) ∈ dataAccesses i s) :
        ∀ j < n, a + BitVec.ofNat 64 j ≠ p := by
      intro j hj eq
      apply outside
      rw [← eq]
      exact inside _ used rfl j hj
    cases op
    case str size src addr =>
      have blocked := avoid bounded (show (⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ : DataAccess) ∈ _
        from by simp [dataAccesses])
      simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_setMem, mem_advance]
      all_goals first | rfl | exact store_outside _ _ _ _ _ blocked
    case stp w srcA srcB addr =>
      have first := avoid bounded (locality_stp_first_member w srcA srcB addr s)
      have second := avoid bounded (locality_stp_second_member w srcA srcB addr s)
      cases w <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp,
        pairSize, pairStep, Bool.false_eq_true, if_false, if_true] at first second ⊢
      all_goals repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_setMem, mem_advance]
      all_goals first | rfl | exact (store_outside _ _ _ _ _ second).trans (store_outside _ _ _ _ _ first)
    case ldr =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
    case ldp =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
    case addSubCarry =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    case dataProc3 =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execDataProc3]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    case condSelect =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execCondSelect]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    all_goals first | exact pure _ rfl | simp [localInstruction, permittedInstruction, extraScalar] at localOp

set_option maxRecDepth 18000 in
theorem restore_path {scope : BorrowScope} {base : Word} {small out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedExecution base small events out)
    (actual : Arm64.State) (seen : small = view scope actual) :
    ∃ final, LinkedExecution base actual events final ∧ out = view scope final ∧
      ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil s live =>
    subst s
    exact ⟨actual, .nil _ live, rfl, fun _ _ => rfl⟩
  | @step s out op image obs allowed running site fetched rest ih =>
    subst s
    have eq := operation_view scope op actual allowed rest.first_running
    have event := data_observation_view scope op actual eq
    obtain ⟨endState, checked, endpoint, untouched⟩ := ih _ eq
    have writes : WritesInside scope op actual := by
      intro a hit write i hi
      have related : a ∈ dataAccesses op (view scope actual) := by rwa [data_view]
      cases allowed with
      | call => simp [dataAccesses] at hit
      | localStep localOp =>
        have perm := local_accesses op (view scope actual) localOp rest.first_running a related
        simp only [DataAccess.Allowed, write, if_true, view_mem] at perm
        exact (view_scoped scope actual.mem).write _ ((allPerm_true_iff _ _ _ _).mp perm i hi)
    rw [event]
    exact ⟨endState, .step (routine := image) allowed running site (actual_fetch fetched) checked, endpoint,
      fun p away => (untouched p away).trans (operation_frame scope op actual allowed writes p away)⟩


private theorem pure_view {op : Arm64.Instr} (effect : Crypto.ARM64.Linked.PureOperation op)
    (sc : BorrowScope) (s : Arm64.State) : execute op (view sc s) = view sc (execute op s) := by
  have project (t : Arm64.State) : CPUProjection (view sc t) = CPUProjection t := by cases t; rfl
  have global (t : Arm64.State) : GlobalTail (view sc t) = GlobalTail t := by cases t; rfl
  have complete (t : Arm64.State) : CPUOverlay ((CPUProjection t).setMem t.mem) (GlobalTail t) = t := by
    cases t
    rfl
  have projection : CPUProjection (execute op (view sc s)) = CPUProjection (view sc (execute op s)) := by
    rw [effect.projects, project, project, effect.projects]
  have memory : (execute op (view sc s)).mem = (view sc (execute op s)).mem := by
    rw [effect.keepsMemory, view_mem, view_mem, effect.keepsMemory]
  have globals : GlobalTail (execute op (view sc s)) = GlobalTail (view sc (execute op s)) := by
    rw [effect.keepsPlatform, global, global, effect.keepsPlatform]
  calc
    _ = CPUOverlay ((CPUProjection (execute op (view sc s))).setMem (execute op (view sc s)).mem)
      (GlobalTail (execute op (view sc s))) := (complete _).symm
    _ = CPUOverlay ((CPUProjection (view sc (execute op s))).setMem (view sc (execute op s)).mem)
      (GlobalTail (view sc (execute op s))) := by rw [projection, memory, globals]
    _ = _ := complete _

private theorem linked_view {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op)
    (sc : BorrowScope) (s : Arm64.State) (running : (execute op (view sc s)).status = .Running) :
    execute op (view sc s) = view sc (execute op s) := by
  cases admitted with
  | localStep check => exact operation_view sc _ s (.localStep check) running
  | call word => exact operation_view sc _ s (.call word) running
  | pure effect => exact pure_view effect sc s

private theorem linked_write_frame {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op)
    (sc : BorrowScope) (s : Arm64.State) (running : (execute op (view sc s)).status = .Running)
    (p : Word) (outside : ¬sc.exclusive p) : (execute op s).mem.cells p = s.mem.cells p := by
  cases admitted with
  | call => rfl
  | pure effect => rw [effect.keepsMemory]
  | localStep check =>
    apply operation_frame sc _ s (.localStep check) _ p outside
    intro a hit write i fits
    have inView : a ∈ dataAccesses op (view sc s) := by rwa [data_view]
    have perm := local_accesses op (view sc s) check running a inView
    simp only [DataAccess.Allowed, write, if_true, view_mem] at perm
    exact (view_scoped sc s.mem).write _ ((allPerm_true_iff _ _ _ _).mp perm i fits)

/-- Lift a linked execution on a permission view to the complete caller memory.
    The view restricts authority while preserving every physical byte value. -/
theorem restore_linked_path {Image : Type} {imageAt : Image → Arm64.Program}
    {scope : BorrowScope} {small out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.ARM64.Linked.LinkedExecution imageAt small events out)
    (actual : Arm64.State) (seen : small = view scope actual) :
    ∃ final, Crypto.ARM64.Linked.LinkedExecution imageAt actual events final ∧
      out = view scope final ∧ ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil s live =>
    subst s
    exact ⟨actual, .nil _ live, rfl, fun _ _ => rfl⟩
  | @step s out op image obs allowed running site fetched rest ih =>
    subst s
    have runs := rest.first_running
    have eq := linked_view allowed scope actual runs
    have event := data_observation_view scope op actual eq
    obtain ⟨endState, checked, endpoint, untouched⟩ := ih _ eq
    rw [event]
    exact ⟨endState, .step (routine := image) allowed running site (actual_fetch fetched) checked, endpoint,
      fun p away => (untouched p away).trans (linked_write_frame allowed scope actual runs p away)⟩

end Crypto.BlsFp12Mul.ARM64
