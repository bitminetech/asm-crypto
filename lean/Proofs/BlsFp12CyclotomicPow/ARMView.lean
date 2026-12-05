import Proofs.BlsFp12Mul.ARMView
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar local_accesses)
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_pc view_scoped data_view operation_view data_observation_view)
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
    (allowed : Operation op) (bounded : WritesInside sc op s) (p : Word) (outside : ¬sc.exclusive p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | pure effects => rw [effects.keepsMemory]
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
        pairSize, pairStep, Bool.false_eq_true, if_false] at first second ⊢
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

private theorem pure_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (effects : PureOperation op) : execute op (view sc s) = view sc (execute op s) := by
  have cpu : CPUProjection (execute op (view sc s)) = CPUProjection (execute op s) := by
    rw [effects.projects, effects.projects]
    cases s
    rfl
  have memory : (execute op (view sc s)).mem = (view sc (execute op s)).mem := by
    rw [effects.keepsMemory, view_mem, view_mem, effects.keepsMemory]
  have global : GlobalTail (execute op (view sc s)) = GlobalTail (execute op s) := by
    rw [effects.keepsPlatform, effects.keepsPlatform]
    cases s
    rfl
  have rebuilt (t : Arm64.State) : CPUOverlay ((CPUProjection t).setMem t.mem) (GlobalTail t) = t := by
    cases t
    rfl
  rw [← rebuilt (execute op (view sc s)), ← rebuilt (view sc (execute op s)), memory]
  have projView (t : Arm64.State) : CPUProjection (view sc t) = CPUProjection t := by cases t; rfl
  have globalView (t : Arm64.State) : GlobalTail (view sc t) = GlobalTail t := by cases t; rfl
  rw [projView, globalView, cpu, global]

set_option maxRecDepth 18000 in
theorem restore_path {scope : BorrowScope} {I : Type} {program : I → Arm64.Program} {small out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedExecution program small events out)
    (actual : Arm64.State) (seen : small = view scope actual) :
    ∃ final, LinkedExecution program actual events final ∧ out = view scope final ∧
      ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil s live =>
    subst s
    exact ⟨actual, .nil _ live, rfl, fun _ _ => rfl⟩
  | @step s out op image obs allowed running site fetched rest ih =>
    subst s
    have eq : execute op (view scope actual) = view scope (execute op actual) := by
      cases allowed with
      | call d => exact operation_view scope _ actual (.call d) rest.first_running
      | localStep localOp => exact operation_view scope _ actual (.localStep localOp) rest.first_running
      | pure effects => exact pure_view scope _ actual effects
    have event := data_observation_view scope op actual eq
    obtain ⟨endState, checked, endpoint, untouched⟩ := ih _ eq
    have writes : WritesInside scope op actual := by
      intro a hit write i hi
      have related : a ∈ dataAccesses op (view scope actual) := by rwa [data_view]
      cases allowed with
      | call => simp [dataAccesses] at hit
      | pure effects => simp only [effects.noAccess, List.not_mem_nil] at hit
      | localStep localOp =>
        have perm := local_accesses op (view scope actual) localOp rest.first_running a related
        simp only [DataAccess.Allowed, write, if_true, view_mem] at perm
        exact (view_scoped scope actual.mem).write _ ((allPerm_true_iff _ _ _ _).mp perm i hi)
    rw [event]
    exact ⟨endState, .step (routine := image) allowed running site (actual_fetch fetched) checked, endpoint,
      fun p away => (untouched p away).trans (operation_frame scope op actual allowed writes p away)⟩

theorem path_frame {I : Type} {program : I → Arm64.Program} {s out : Arm64.State}
    {events : List InstructionObservation} (path : LinkedExecution program s events out)
    {scope : BorrowScope} (authority : Crypto.HMACSHA256.ARM64.ScopedPermissions scope s.mem)
    (p : Word) (away : ¬scope.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step curr final op routine obs allowed running declared fetched tail ih =>
    let one := LinkedExecution.step (imageAt := program) allowed running declared fetched (.nil _ tail.first_running)
    have access := one.borrowed_accesses authority
    have touched := access (instructionObservation op curr) (List.mem_cons_self)
    have writes : WritesInside scope op curr := by
      intro a used written i hi
      exact touched.2.1 _ ⟨a, used, written, i, hi, rfl⟩
    exact (ih (authority.transport one.keeps_permissions)).trans
      (operation_frame scope op curr allowed writes p away)

end Crypto.BlsFp12CyclotomicPow.ARM64
