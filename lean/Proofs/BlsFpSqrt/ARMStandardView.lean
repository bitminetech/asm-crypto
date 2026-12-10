import Proofs.BlsFpSqrt.ARMStandardRestricted
import Proofs.ARM64.LinkedExecution
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_scope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
noncomputable def view (scope : BorrowScope) (s : Arm64.State) : Arm64.State := s.setMem (restrictMem scope s.mem)
theorem view_scoped (sc : BorrowScope) (mem : Arm64.Memory) : ScopedPermissions sc (restrictMem sc mem) :=
  ⟨(restricted_scope sc mem).read, (restricted_scope sc mem).exec, (restricted_scope sc mem).write⟩
@[simp] theorem view_mem (sc : BorrowScope) (s : Arm64.State) : (view sc s).mem = restrictMem sc s.mem := rfl
@[simp] theorem view_pc (sc : BorrowScope) (s : Arm64.State) : (view sc s).pc = s.pc := rfl
@[simp] theorem view_live (sc : BorrowScope) (s : Arm64.State) : (view sc s).status = s.status := rfl
@[simp] theorem view_sp (sc : BorrowScope) (s : Arm64.State) : (view sc s).sp = s.sp := rfl
@[simp] theorem view_reg (sc : BorrowScope) (s : Arm64.State) (r : Arm64.Reg) :
    (view sc s).readReg64 r = s.readReg64 r := locality_read_setMem _ _ _
end Crypto.BlsFpSqrt.ARM64.Standard
