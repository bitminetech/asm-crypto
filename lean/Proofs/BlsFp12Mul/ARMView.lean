import Proofs.BlsFp12Mul.ARMLinked
import Proofs.BlsFp6Mul.RISCVMemoryView

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction local_cases local_accesses extraScalar)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrict_write8 restrict_write32 restrict_write64
  restricted_read8 restricted_read32 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305 (Word)

noncomputable def view (scope : BorrowScope) (s : Arm64.State) : Arm64.State :=
  s.setMem (restrictMem scope s.mem)

theorem view_scoped (sc : BorrowScope) (mem : Arm64.Memory) : ScopedPermissions sc (restrictMem sc mem) :=
  ⟨(restricted_scope sc mem).read, (restricted_scope sc mem).exec, (restricted_scope sc mem).write⟩

@[simp] theorem view_mem (sc : BorrowScope) (s : Arm64.State) : (view sc s).mem = restrictMem sc s.mem := rfl
@[simp] theorem view_pc (sc : BorrowScope) (s : Arm64.State) : (view sc s).pc = s.pc := rfl
@[simp] theorem view_live (sc : BorrowScope) (s : Arm64.State) : (view sc s).status = s.status := rfl
@[simp] theorem view_sp (sc : BorrowScope) (s : Arm64.State) : (view sc s).sp = s.sp := rfl

@[simp] theorem view_reg (sc : BorrowScope) (s : Arm64.State) (r : Arm64.Reg) :
    (view sc s).readReg64 r = s.readReg64 r := locality_read_setMem _ _ _

private theorem readSized_view (sc : BorrowScope) (m : Arm64.Memory) (w : Arm64.MemWidth) (sign : Bool) (p : Word) :
    (restrictMem sc m).readSized w sign p = m.readSized w sign p := by
  cases w <;> simp [Arm64.Memory.readSized, Arm64.Memory.read16]

private theorem writeSized_view (sc : BorrowScope) (m : Arm64.Memory) (w : Arm64.MemWidth) (p value : Word) :
    restrictMem sc (m.writeSized w p value) = (restrictMem sc m).writeSized w p value := by
  cases w <;> simp [Arm64.Memory.writeSized, Arm64.Memory.write16, restrict_write8]

theorem data_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State) :
    dataAccesses op (view sc s) = dataAccesses op s := by
  cases op <;> simp only [dataAccesses, view, locality_address_setMem]

private theorem read_guard {sc : BorrowScope} {m : Arm64.Memory} {p : Word} {n : Nat}
    (ready : (restrictMem sc m).canRead p n = true) :
    (restrictMem sc m).canRead p n = m.canRead p n := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at ready
  have perm := (allPerm_true_iff _ _ _ _).mp ready.1
  exact restricted_read (fun i hi => (view_scoped sc m).read _ (perm i hi))

private theorem write_guard {sc : BorrowScope} {m : Arm64.Memory} {p : Word} {n : Nat}
    (ready : (restrictMem sc m).canWrite p n = true) :
    (restrictMem sc m).canWrite p n = m.canWrite p n := by
  have perm := (allPerm_true_iff _ _ _ _).mp ready
  exact restricted_write (fun i hi => (view_scoped sc m).write _ (perm i hi))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem local_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (admitted : localInstruction op = true)
    (live : (execute op (view sc s)).status = .Running) :
    execute op (view sc s) = view sc (execute op s) := by
  have permitted := local_accesses op (view sc s) admitted live
  rw [data_view, view_mem] at permitted
  have freeCommute (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
      execute i (view sc s) = view sc (execute i s) := by
    change Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem (restrictMem sc s.mem)) =
      view sc (Arm64.execInstWithSvc Arm64.noSyscalls i s)
    rw [memory_free_setMem i free]
    have mem := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
    rw [locality_setMem_self, locality_mem_setMem] at mem
    rw [view, mem]
  cases op
  case ldr w size signed dst addr =>
    have grant : (restrictMem sc s.mem).canRead (Arm64.evalAddrMode s addr).1 size.bytes = true :=
      permitted ⟨false, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses])
    have eq := read_guard grant
    simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, view, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, eq, readSized_view]
    repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_writeReg_setMem,
      locality_advance_setMem, locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
  case str size src addr =>
    have grant : (restrictMem sc s.mem).canWrite (Arm64.evalAddrMode s addr).1 size.bytes = true :=
      permitted ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses])
    have eq := write_guard grant
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStr, view, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, locality_read_setMem, eq]
    repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      locality_mem_status, locality_mem_writeReg64, mem_advance, locality_mem_setMem,
      locality_setMem_twice, writeSized_view]
  case ldp w signed dstA dstB addr =>
    have one : (restrictMem sc s.mem).canRead (Arm64.evalAddrMode s addr).1 (pairSize w signed).bytes = true :=
      permitted _ (locality_ldp_first_member w signed dstA dstB addr s)
    have two : (restrictMem sc s.mem).canRead ((Arm64.evalAddrMode s addr).1 + pairStep w signed)
        (pairSize w signed).bytes = true := permitted _ (locality_ldp_second_member w signed dstA dstB addr s)
    have first := read_guard one
    have second := read_guard two
    cases w <;> cases signed <;>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp, view, locality_alignment_setMem,
        locality_address_setMem, locality_mem_setMem, pairSize, pairStep, Bool.false_eq_true, if_false, if_true] at first second ⊢
    all_goals rw [first, second]
    all_goals simp only [readSized_view]
    all_goals repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_writeReg_setMem,
      locality_advance_setMem, locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
  case stp w srcA srcB addr =>
    have one : (restrictMem sc s.mem).canWrite (Arm64.evalAddrMode s addr).1 (pairSize w false).bytes = true :=
      permitted _ (locality_stp_first_member w srcA srcB addr s)
    have two : (restrictMem sc s.mem).canWrite ((Arm64.evalAddrMode s addr).1 + pairStep w false)
        (pairSize w false).bytes = true := permitted _ (locality_stp_second_member w srcA srcB addr s)
    have first := write_guard one
    have second := write_guard two
    cases w <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp, view, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, locality_read_setMem, pairSize, pairStep, Bool.false_eq_true, if_false] at first second ⊢
    all_goals rw [first, second]
    all_goals repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      locality_mem_status, locality_mem_writeReg64, mem_advance, locality_mem_setMem, locality_setMem_twice,
      writeSized_view]
  case addSubCarry w op dst a b =>
    cases s; cases w <;> cases op <;> cases dst <;> rfl
  case condSelect w ty cond dst a b =>
    cases s; cases w <;> cases ty <;> cases dst <;> rfl
  case dataProc3 w op dst a b c =>
    cases s; cases w <;> cases op <;> cases dst <;> rfl
  all_goals first | exact freeCommute _ rfl | simp [localInstruction, permittedInstruction, extraScalar] at admitted

theorem operation_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (allowed : LinkedOperation op) (live : (execute op (view sc s)).status = .Running) :
    execute op (view sc s) = view sc (execute op s) := by
  cases allowed with
  | localStep ordinary => exact local_view sc op s ordinary live
  | call d => cases s; rfl

theorem data_observation_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (same : execute op (view sc s) = view sc (execute op s)) :
    instructionObservation op (view sc s) = instructionObservation op s := by
  have after : Arm64.execInstWithSvc Arm64.noSyscalls op (view sc s) =
      view sc (Arm64.execInstWithSvc Arm64.noSyscalls op s) := same
  simp only [instructionObservation, after, view_pc, view_sp, data_view]

end Crypto.BlsFp12Mul.ARM64
