import Proofs.KzgChallenge.ARMSha

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction local_cases extraScalar local_accesses)
open Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ChaCha20.ARM64 (execute)
local notation "MemWord" => BitVec 64

private theorem writeSized_read (m : Arm64.Memory) (sz : Arm64.MemWidth) (dest value p : BitVec 64) (n : Nat)
    (read : m.canRead p n = true) : (m.writeSized sz dest value).canRead p n = true := by
  cases sz
  · exact canRead_write8 _ _ _ _ _ read
  · unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ read)
  · exact canRead_write32 _ _ _ _ _ read
  · exact canRead_write64 _ _ _ _ _ read

private theorem same_memory_read {s t : State} {p : BitVec 64} {n : Nat}
    (read : s.mem.canRead p n = true) (same : t.mem = s.mem) : t.mem.canRead p n = true := by
  rw [same]
  exact read

set_option maxHeartbeats 4000000 in
private theorem permitted_read (op : Instr) (allowed : permittedInstruction op = true) (s : State)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls op s).mem.canRead p n = true := by
  cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  case str size rt addr =>
    simp only [Arm64.execInstWithSvc, Arm64.execStr]
    repeat' split
    all_goals try simp only [mem_advance, locality_mem_writeReg64, locality_mem_setMem]
    all_goals first | exact read | exact writeSized_read _ _ _ _ _ _ read
  case stp w rt1 rt2 addr =>
    simp only [Arm64.execInstWithSvc, Arm64.execStp]
    repeat' split
    all_goals try simp only [mem_advance, locality_mem_writeReg64, locality_mem_setMem]
    all_goals first
      | exact read
      | exact writeSized_read _ _ _ _ _ _ (writeSized_read _ _ _ _ _ _ read)
  all_goals apply same_memory_read read
  all_goals simp only [Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp,
    Arm64.execAddSubImm, Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield,
    Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1]
  all_goals repeat' split
  all_goals rfl


private theorem extended_read (op : Instr) (allowed : Crypto.Poly1305.ARM64.extraScalar op = true)
    (s : State) (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls op s).mem.canRead p n = true := by
  cases op <;> simp only [Crypto.Poly1305.ARM64.extraScalar, Bool.false_eq_true] at allowed
  all_goals
    simp only [Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
    repeat' split <;> exact read

theorem linked_readable {ImageType : Type} {code : ImageType → Arm64.Program}
    {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution code s events out) (p : BitVec 64) (n : Nat)
    (read : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | @step s _ op _ _ allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep admitted =>
      rcases local_cases admitted with standard | extended
      · exact permitted_read op standard s p n read
      · exact extended_read op extended s p n read
    | call offset => exact read
    | pure effect =>
      change (Crypto.ChaCha20.ARM64.execute op s).mem.canRead p n = true
      rw [effect.keepsMemory]
      exact read

private theorem store_outside (m : Arm64.Memory) (p a : MemWord) (w : Arm64.MemWidth) (v : MemWord)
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
    (allowed : LinkedOperation op) (bounded : WritesInside sc op s) (p : MemWord) (outside : ¬sc.exclusive p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | localStep localOp =>
    have pure (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
        (execute i s).mem.cells p = s.mem.cells p := by
      have same := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
      simpa only [locality_setMem_self, locality_mem_setMem] using congrArg (fun m : Arm64.Memory => m.cells p) same
    have avoid {a : MemWord} {n : Nat} {i : Arm64.Instr}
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


theorem linked_frame {ImageType : Type} {code : ImageType → Arm64.Program}
    {scope : BorrowScope} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution code s events out) (rights : ScopedPermissions scope s.mem)
    (p : MemWord) (away : ¬scope.exclusive p) (running : out.status = .Running) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op loc tail allowed live site fetched rest ih =>
    have step : LinkedExecution code s [instructionObservation op s] (execute op s) :=
      LinkedExecution.step (routine := loc) allowed live site fetched (.nil _ rest.first_running)
    have safe := step.borrowed_accesses rights
    have nextRights : ScopedPermissions scope (execute op s).mem :=
      rights.transport (fun p => step.keeps_permissions p)
    have after := ih nextRights running
    refine after.trans ?_
    cases allowed with
    | call k => rfl
    | pure effects => rw [effects.keepsMemory]
    | localStep kind =>
      apply operation_frame scope op s (.localStep kind) _ p away
      intro a member writes i within
      exact (safe _ (List.mem_singleton_self _)).2.1 _ ⟨a, member, writes, i, within, rfl⟩

end Crypto.Kzg.Challenge.ARM64
