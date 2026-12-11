import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.BlsFpSqrt.RISCVStandardViewOps
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation
import Proofs.SHA512OneShot.PermissionView

namespace Crypto.SHA512OneShot.RISCV64

open LeanRV64D (instruction)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace BorrowedInstruction NativeOp nativeInstruction or_immediate_retires)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.SHA512OneShot
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)
open Crypto.BlsFpSqrt.ARM64.Restricted
open Crypto.X25519.Invert.RISCV64 (operands_retire)

private theorem ambient_retire {m : Machine} {s : CPU} {ast : instruction} {op : NativeOp}
    (board : ScalarBoard m) (state : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : op.valid = true) (mem : OperandMemory s (op.accesses s))
    (project : nativeInstruction (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  unfold nativeInstruction at project
  split at project
  next imm src dst astShape =>
    have shape := Option.some.inj project
    subst op
    cases src
    cases dst
    dsimp only at astShape
    rw [astShape]
    exact or_immediate_retires m s state _ _ _
  next notOri =>
    cases op with
    | orImmediate dst src imm =>
      cases parsed : Crypto.X25519.Invert.RISCV64.instruction (4, ast) <;>
        simp [NativeOp.width, parsed] at project
    | core op =>
      cases parsed : Crypto.X25519.Invert.RISCV64.instruction (op.width, ast) with
      | none => simp [NativeOp.width, parsed] at project
      | some found =>
        have one : found = op := by simpa [NativeOp.width, parsed] using project
        rw [one] at parsed
        exact operands_retire board state even legal mem parsed

open Crypto.RISCV64 (Memory)

@[simp] private theorem memoryView_read8 (policy : Addr → Option Arm64.Perm) (m : Arm64.Memory) (p : Addr) :
    (memoryView policy m).read8 p = m.read8 p := rfl
open Crypto.AES128CTR.RISCV64 (Op)

def policyView (policy : Addr → Option Arm64.Perm) (s : CPU) : CPU :=
  s.write (memoryView policy s.mem)

@[simp] theorem policyReg (policy : Addr → Option Arm64.Perm) (s : CPU) (r : Crypto.RISCV64.Reg) :
    (policyView policy s).reg r = s.reg r := rfl

private theorem scalar_view (policy : Addr → Option Arm64.Perm)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false) (op : Crypto.RISCV64.Instruction) (s : CPU) :
    op.step (policyView policy s) = policyView policy (op.step s) := by
  rcases op with ⟨op, width⟩
  cases op
  case load w d base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, policyView,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg, Arm64.Memory.read32, Arm64.Memory.read64, memoryView_read8,
      Arm64.Memory.write32, Arm64.Memory.write64, memoryView_write8 _ stable]
  case store w r base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, policyView,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, Arm64.Memory.read32, Arm64.Memory.read64, memoryView_read8,
      Arm64.Memory.write32, Arm64.Memory.write64, memoryView_write8 _ stable]
  case branch b x y off =>
    simp only [Crypto.RISCV64.Instruction.step, policyReg]
    split <;> rfl
  all_goals rfl

theorem step_view (policy : Addr → Option Arm64.Perm)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false) (op : Op) (s : CPU) :
    op.step (policyView policy s) = policyView policy (op.step s) := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_view policy stable i s
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord =>
    simp [Op.step, policyView, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, Arm64.Memory.read32, Arm64.Memory.read64, memoryView_read8,
      Arm64.Memory.write32, Arm64.Memory.write64, memoryView_write8 _ stable]
  | setIfZero | xorImmediate => rfl
  | branchNonnegative =>
    simp only [Op.step, policyReg]
    split <;> rfl

private theorem native_view_step (policy : Addr → Option Arm64.Perm)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false) (op : NativeOp) (s : CPU) :
    op.step (policyView policy s) = policyView policy (op.step s) := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op => exact step_view policy stable op s

private theorem native_view_accesses (policy : Addr → Option Arm64.Perm) (op : NativeOp) (s : CPU) :
    op.accesses (policyView policy s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem native_frame (scope : BorrowScope) (op : NativeOp) (s : CPU)
    (granted : ∀ a ∈ op.accesses s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.op_frame scope s op granted p outside

private theorem policyAccess {policy : Addr → Option Arm64.Perm} {s : CPU}
    (grants : PermissionView policy s.mem) (a : Access)
    (allowed : a.permitted (policyView policy s).mem = true) : a.permitted s.mem = true := by
  cases a <;> simp only [Access.permitted, Bool.and_eq_true] at allowed ⊢
  · exact ⟨allowed.1, permissionView_exec grants allowed.2⟩
  · exact ⟨allowed.1, permissionView_read grants allowed.2⟩
  · exact ⟨allowed.1, permissionView_write grants allowed.2⟩

set_option maxRecDepth 8192 in
theorem schedule_observed {scope : BorrowScope} {s out events}
    {policy : Addr → Option Arm64.Perm}
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false)
    (policyRights : ∀ mem, ScopedPermissions scope (memoryView policy mem))
    (path : BorrowedSailTrace scope.protected s events out)
    (env : MemorySchedule scope.protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement scope.protected s (policyView policy actual))
    (grants : PermissionView policy actual.mem)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m actual) :
    ∃ next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick m actual events next final ∧ StateAgrees next final ∧
      BorrowAgreement scope.protected out (policyView policy final) ∧ SystemRegistersAgree m next ∧
      (∀ p, scope.shared p → ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  induction path generalizing tick actual m with
  | nil => exact ⟨m, actual, .nil _ _ _, state, same, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @step s out op events proof rest ih =>
    let cur := actual.write (env.advance tick actual)
    let resumed := resumeRAM m cur.mem
    have masked : BorrowAgreement scope.protected (policyView policy actual) (policyView policy cur) := by
      refine ⟨rfl, rfl, ?_⟩
      intro p held
      exact congrArg (fun b => some (policy p, b))
        (Crypto.ARM64.Imported.read8_of_cell p (env.preserves tick actual p held))
    have agree := same.trans masked
    have current := proof.transport agree
    have rights := policyRights actual.mem
    have curGrants := permissionView_env grants (env.preserves tick actual)
      (fun p h => by
        simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_true, Bool.and_eq_true] at h
        exact rights.read p h.1)
      (fun p h => .inr (rights.write p (by simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using h)))
      (fun p h => rights.exec p (by simpa [Arm64.Memory.canExec, Arm64.Memory.allPerm] using h))
    have fetch : FetchPlacement cur.mem cur.pc :=
      ⟨current.fetch.1, current.fetch.2.1, permissionView_exec curGrants current.fetch.2.2⟩
    have observed := op.accesses_agree agree
    rw [native_view_accesses] at observed
    have permitted : (op.accesses cur).all (Access.permitted (policyView policy cur).mem) = true := by
      rw [← native_view_accesses]
      exact current.permitted.permitted
    have mem : OperandMemory cur (op.accesses cur) := by
      refine ⟨List.all_eq_true.mpr (fun a hit => policyAccess curGrants a (List.all_eq_true.mp permitted a hit)), ?_⟩
      rw [← native_view_accesses]
      exact current.permitted.placed
    have board' : ScalarBoard resumed := board.replaceRAM _
    have state' : StateAgrees resumed cur := resumeRAM_registers m actual _ state.regs
    obtain ⟨ast, decode, project⟩ := current.decoded resumed board'.decode
    have decode' : decodeFetched resumed (instructionBits cur.mem cur.pc) = some (op.width, .ok ast resumed) := by
      exact decode
    obtain ⟨after, retire, next, systemStep⟩ := ambient_retire board' state' fetch.1 current.valid mem project
    have step := stepScalar_of_fetch (board'.fetch state'.regs.pc state'.ram fetch) decode' board'.compressed retire
    have afterAgree := op.step_agrees agree proof.within
    rw [native_view_step policy stable] at afterAgree
    have physical : BorrowedInstruction scope.protected cur op :=
      ⟨current.code, fetch, current.decoded, mem, by simpa only [native_view_accesses] using current.within, current.valid⟩
    have one : BorrowedSailTrace scope.protected cur (op.accesses cur :: []) (op.step cur) :=
      .step physical (.nil _)
    have nextGrants := permissionView_transport curGrants (fun p => (op.permissions cur p).symm)
      (fun p h => one.keepsRead p 1 h)
    obtain ⟨result, final, schedule, relation, cells, system, shared⟩ :=
      ih (tick + 1) (op.step cur) afterAgree nextGrants after (board'.of_system systemStep) next
    have run := OpSchedule.cons (env := env) (tick := tick) (s := actual) decode' project step schedule
    rw [← observed] at run
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    refine ⟨result, final, run, relation, cells, resumedRegisters.trans (systemStep.trans system), ?_⟩
    intro p held outside
    exact (shared p held outside).trans ((native_frame scope op cur
      (fun a hit => permitted_access_borrow (policyRights cur.mem) _ (List.all_eq_true.mp permitted a hit))
      p outside).trans (env.preserves tick actual p (.inl held)).symm)

end Crypto.SHA512OneShot.RISCV64
