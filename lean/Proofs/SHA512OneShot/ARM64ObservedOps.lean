import Proofs.SHA512OneShot.PermissionView
import Proofs.BlsFpSqrt.ARMStandardViewOps
import Proofs.ARM64.LinkedExecution

namespace Crypto.SHA512OneShot.ARM64
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction local_cases local_accesses extraScalar)

open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305 (Word)
def observedView (policy : Address → Option Arm64.Perm) (s : Arm64.State) : Arm64.State :=
  s.setMem (memoryView policy s.mem)

private theorem readSized_view (policy : Address → Option Arm64.Perm) (m : Arm64.Memory) (w : Arm64.MemWidth) (sign : Bool) (p : Word) :
    (memoryView policy m).readSized w sign p = m.readSized w sign p := by
  cases w <;> rfl

private theorem writeSized_view (policy : Address → Option Arm64.Perm)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false) (m : Arm64.Memory) (w : Arm64.MemWidth) (p value : Word) :
    memoryView policy (m.writeSized w p value) = (memoryView policy m).writeSized w p value := by
  cases w <;> simp only [Arm64.Memory.writeSized, Arm64.Memory.write16, Arm64.Memory.write32,
    Arm64.Memory.write64, memoryView_write8 _ stable]

theorem data_view (policy : Address → Option Arm64.Perm) (op : Arm64.Instr) (s : Arm64.State) :
    dataAccesses op (observedView policy s) = dataAccesses op s := by
  cases op <;> simp only [dataAccesses, observedView, locality_address_setMem]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem local_view (policy : Address → Option Arm64.Perm) (op : Arm64.Instr) (s : Arm64.State)
    (granted : PermissionView policy s.mem)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false)
    (admitted : localInstruction op = true)
    (live : (execute op (observedView policy s)).status = .Running) :
    execute op (observedView policy s) = observedView policy (execute op s) := by
  have permitted := local_accesses op (observedView policy s) admitted live
  rw [data_view] at permitted
  have freeCommute (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
      execute i (observedView policy s) = observedView policy (execute i s) := by
    change Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem (memoryView policy s.mem)) =
      observedView policy (Arm64.execInstWithSvc Arm64.noSyscalls i s)
    rw [memory_free_setMem i free]
    have mem := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
    rw [locality_setMem_self, locality_mem_setMem] at mem
    rw [observedView, mem]
  cases op
  case ldr w size signed dst addr =>
    have grant : (memoryView policy s.mem).canRead (Arm64.evalAddrMode s addr).1 size.bytes = true :=
      permitted ⟨false, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses])
    have eq := grant.trans (permissionView_read granted grant).symm
    simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, observedView, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, eq, readSized_view]
    repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_writeReg_setMem,
      locality_advance_setMem, locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
  case str size src addr =>
    have grant : (memoryView policy s.mem).canWrite (Arm64.evalAddrMode s addr).1 size.bytes = true :=
      permitted ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses])
    have eq := grant.trans (permissionView_write granted grant).symm
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStr, observedView, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, locality_read_setMem, eq]
    repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      locality_mem_status, locality_mem_writeReg64, mem_advance, locality_mem_setMem,
      locality_setMem_twice, writeSized_view _ stable]
  case ldp w signed dstA dstB addr =>
    have one : (memoryView policy s.mem).canRead (Arm64.evalAddrMode s addr).1 (pairSize w signed).bytes = true :=
      permitted _ (locality_ldp_first_member w signed dstA dstB addr s)
    have two : (memoryView policy s.mem).canRead ((Arm64.evalAddrMode s addr).1 + pairStep w signed)
        (pairSize w signed).bytes = true := permitted _ (locality_ldp_second_member w signed dstA dstB addr s)
    have first := one.trans (permissionView_read granted one).symm
    have second := two.trans (permissionView_read granted two).symm
    cases w <;> cases signed <;>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp, observedView, locality_alignment_setMem,
        locality_address_setMem, locality_mem_setMem, pairSize, pairStep, Bool.false_eq_true, if_false, if_true] at first second ⊢
    all_goals rw [first, second]
    all_goals simp only [readSized_view]
    all_goals repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_writeReg_setMem,
      locality_advance_setMem, locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
  case stp w srcA srcB addr =>
    have one : (memoryView policy s.mem).canWrite (Arm64.evalAddrMode s addr).1 (pairSize w false).bytes = true :=
      permitted _ (locality_stp_first_member w srcA srcB addr s)
    have two : (memoryView policy s.mem).canWrite ((Arm64.evalAddrMode s addr).1 + pairStep w false)
        (pairSize w false).bytes = true := permitted _ (locality_stp_second_member w srcA srcB addr s)
    have first := one.trans (permissionView_write granted one).symm
    have second := two.trans (permissionView_write granted two).symm
    cases w <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp, observedView, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, locality_read_setMem, pairSize, pairStep, Bool.false_eq_true, if_false] at first second ⊢
    all_goals rw [first, second]
    all_goals repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      locality_mem_status, locality_mem_writeReg64, mem_advance, locality_mem_setMem, locality_setMem_twice,
      writeSized_view _ stable]
  case addSubCarry w op dst a b =>
    cases s; cases w <;> cases op <;> cases dst <;> rfl
  case condSelect w ty cond dst a b =>
    cases s; cases w <;> cases ty <;> cases dst <;> rfl
  case dataProc3 w op dst a b c =>
    cases s; cases w <;> cases op <;> cases dst <;> rfl
  all_goals first | exact freeCommute _ rfl | simp [localInstruction, permittedInstruction, extraScalar] at admitted

theorem operation_view (policy : Address → Option Arm64.Perm) (op : Arm64.Instr) (s : Arm64.State)
    (granted : PermissionView policy s.mem)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false)
    (allowed : LinkedOperation op) (live : (execute op (observedView policy s)).status = .Running) :
    execute op (observedView policy s) = observedView policy (execute op s) := by
  cases allowed with
  | localStep ordinary => exact local_view policy op s granted stable ordinary live
  | call d => cases s; rfl

@[simp] theorem observedView_mem (policy : Address → Option Arm64.Perm) (s : Arm64.State) :
    (observedView policy s).mem = memoryView policy s.mem := rfl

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

private theorem pure_view {op : Arm64.Instr} (effect : Crypto.ARM64.Linked.PureOperation op)
    (policy : Address → Option Arm64.Perm) (s : Arm64.State) : execute op (observedView policy s) = observedView policy (execute op s) := by
  have project (t : Arm64.State) : CPUProjection (observedView policy t) = CPUProjection t := by cases t; rfl
  have global (t : Arm64.State) : GlobalTail (observedView policy t) = GlobalTail t := by cases t; rfl
  have complete (t : Arm64.State) : CPUOverlay ((CPUProjection t).setMem t.mem) (GlobalTail t) = t := by
    cases t
    rfl
  have projection : CPUProjection (execute op (observedView policy s)) = CPUProjection (observedView policy (execute op s)) := by
    rw [effect.projects, project, project, effect.projects]
  have memory : (execute op (observedView policy s)).mem = (observedView policy (execute op s)).mem := by
    rw [effect.keepsMemory, observedView_mem, observedView_mem, effect.keepsMemory]
  have globals : GlobalTail (execute op (observedView policy s)) = GlobalTail (observedView policy (execute op s)) := by
    rw [effect.keepsPlatform, global, global, effect.keepsPlatform]
  calc
    _ = CPUOverlay ((CPUProjection (execute op (observedView policy s))).setMem (execute op (observedView policy s)).mem)
      (GlobalTail (execute op (observedView policy s))) := (complete _).symm
    _ = CPUOverlay ((CPUProjection (observedView policy (execute op s))).setMem (observedView policy (execute op s)).mem)
      (GlobalTail (observedView policy (execute op s))) := by rw [projection, memory, globals]
    _ = _ := complete _

theorem linked_view {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op)
    (policy : Address → Option Arm64.Perm) (s : Arm64.State) (granted : PermissionView policy s.mem)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false) (running : (execute op (observedView policy s)).status = .Running) :
    execute op (observedView policy s) = observedView policy (execute op s) := by
  cases admitted with
  | localStep check => exact operation_view policy _ s granted stable (.localStep check) running
  | call word => exact operation_view policy _ s granted stable (.call word) running
  | pure effect => exact pure_view effect policy s


theorem linked_frame {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op)
    (sc : BorrowScope) (s : Arm64.State)
    (bounded : WritesInside sc op s) (p : Word) (outside : ¬sc.exclusive p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases admitted with
  | call => rfl
  | pure effect => rw [effect.keepsMemory]
  | localStep check => exact operation_frame sc op s (.localStep check) bounded p outside

end Crypto.SHA512OneShot.ARM64
