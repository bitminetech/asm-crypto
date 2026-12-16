import Proofs.KzgEvalToCoeff.RISCVFrame
import Proofs.KzgExtendedCells.RISCVRootsInvoke

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.Kzg.RootsOfUnity (element element_valid element_contains)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine codeArea LinkedCodeLoaded Op)

theorem Invocation.wrapper_held {base : Addr} {s : CPU} (c : Invocation base s)
    (j : Nat) (inside : j < byteLength riscvInstructions + 2) :
    (scope base s).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid j inside))

private theorem extended_permission (op : Crypto.X25519.Invert.RISCV64.Op) (s : CPU)
    (a : Access) (granted : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases op with
  | shiftRight => exact granted
  | core inner => exact Crypto.AES128CTR.RISCV64.Op.permitted_after inner s a granted

theorem wrapper_permission {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {s out : CPU}
    {tick : Nat} {obs : List (List Access)}
    (run : Crypto.RISCV64.Linked.Scheduled (images base) env tick s obs out)
    (a : Access) (within : a.Within P) (grant : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact grant
  | @step tick before _ tag op tail fetched granted next ih =>
    have eq := a.permitted_agrees before.mem (env.advance tick before) P (env.preserves tick before) within
    exact ih (extended_permission op _ a (eq ▸ grant))

theorem roots_permission {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {s out : CPU}
    {tick : Nat} {obs : List (List Access)}
    (run : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedSchedule base env tick s obs out)
    (a : Access) (within : a.Within P) (grant : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact grant
  | @step tick before _ tag op tail fetched granted next ih =>
    have eq := a.permitted_agrees before.mem (env.advance tick before) P (env.preserves tick before) within
    have beforeStep := eq ▸ grant
    apply ih
    cases op with
    | shiftLeft => exact beforeStep
    | core inner => exact extended_permission inner _ a beforeStep

theorem roots_wider {base : Addr} {P Q : Addr → Prop} {env : MemorySchedule P} {subset : ∀ p, Q p → P p} {s out : CPU}
    {tick : Nat} {obs : List (List Access)}
    (run : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedSchedule base (narrow env subset) tick s obs out)
    (a : Access) (within : a.Within P) (grant : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact grant
  | @step tick before _ tag op tail fetched granted next ih =>
    have eq := a.permitted_agrees before.mem (env.advance tick before) P (env.preserves tick before) within
    have beforeStep := eq ▸ grant
    apply ih
    cases op with
    | shiftLeft => exact beforeStep
    | core inner => exact extended_permission inner _ a beforeStep

structure FirstCall {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (trace : List (List Access)) (actual : Machine) (entry : CPU) : Prop where
  ran : SailWrapper env.schedule 0 env.machine s trace actual entry
  alive : StateAgrees actual entry
  stable : SystemRegistersAgree env.machine actual
  agreement : BorrowAgreement (scope base s).protected (rootEntry base s) entry
  access : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)
  nativeTrace : trace = rootTrace base s
  permission : ∀ a : Access, a.Within (scope base s).protected → a.permitted s.mem = true → a.permitted entry.mem = true

theorem Invocation.first_call {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s) :
    ∃ trace actual entry, FirstCall c env trace actual entry := by
  obtain ⟨path,access⟩ := c.to_roots
  obtain ⟨entry, scheduled, agreement⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e seen a hit => within_scope (access e seen a hit))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside; omega))
  obtain ⟨actual, positive, view, system⟩ := scheduled_wrapper_sail scheduled c.parent_loaded env.parentPlacement
    c.wrapper_held env.ram access env.board env.initial
  exact ⟨_, actual, entry, positive, view, system, agreement, access, rfl, wrapper_permission scheduled⟩

theorem Invocation.root_code_held {base : Addr} {s : CPU} (c : Invocation base s) (r : Routine)
    (j : Nat) (inside : j < byteLength r.bytes + 2) :
    (rootScope base s).shared (r.address (rootsBase base) + BitVec.ofNat 64 j) :=
  .inl ⟨r, caller_region_contains_offset _ (c.rootCodeValid r) j inside⟩

private theorem physical_code {base : Addr} {s entry : CPU} {c : Invocation base s}
    (agreement : BorrowAgreement (scope base s).protected (rootEntry base s) entry) :
    LinkedCodeLoaded (rootsBase base) entry.mem := by
  constructor
  · intro r j inside
    let p := r.address (rootsBase base) + BitVec.ofNat 64 j
    have held := c.root_code_held r j (by omega)
    have actual := agreement.memory p (.inl (c.root_share p held))
    have memory := actual.symm.trans (c.root_fixed held)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ memory)).trans (c.rootsBytes.bytes r j inside)
  · intro r j inside
    let p := r.address (rootsBase base) + BitVec.ofNat 64 j
    have held := c.root_code_held r j (by omega)
    have actual := agreement.memory p (.inl (c.root_share p held))
    have memory := actual.symm.trans (c.root_fixed held)
    change (((entry.mem.perm p).w && !(entry.mem.perm p).x) = false)
    have same : entry.mem.perm p = s.mem.perm p := by simp only [Arm64.Memory.perm, memory]
    rw [same]
    exact c.rootsBytes.readOnly r j inside

private theorem physical_placement {base : Addr} {s entry : CPU} {c : Invocation base s}
    (env : Environment base s) (agreement : BorrowAgreement (scope base s).protected (rootEntry base s) entry) (r : Routine) :
    ChunkCodePlacement r.bytes (r.address (rootsBase base)) entry.mem := by
  have actual j (fit : j < byteLength r.bytes + 2) :
      s.mem.cells (r.address (rootsBase base) + BitVec.ofNat 64 j) =
        entry.mem.cells (r.address (rootsBase base) + BitVec.ofNat 64 j) := by
    let p := r.address (rootsBase base) + BitVec.ofNat 64 j
    have held := c.root_code_held r j fit
    exact (c.root_fixed held).symm.trans
      (agreement.memory p (.inl (c.root_share p held)))
  exact ⟨(env.rootsPlacement r).window,
    (canExec_cells_eq _ _ _ _ actual).symm.trans (env.rootsPlacement r).executable, (env.rootsPlacement r).packed⟩

theorem roots_operation_keeps {scope : BorrowScope} {s : CPU} {op : Op}
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a)) (p : Addr) (outside : ¬scope.exclusive p) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | shiftLeft => rfl
  | core inner =>
    cases inner with
    | shiftRight => rfl
    | core inner => exact Crypto.Kzg.EvalToCoeff.RISCV64.core_frame scope s inner rights p outside

theorem roots_schedule_keeps {base : Addr} {parent child : BorrowScope} {env : MemorySchedule parent.protected}
    {subset : ∀ p, child.protected p → parent.protected p} {tick : Nat} {s out : CPU} {trace : List (List Access)}
    (path : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedSchedule base (narrow env subset) tick s trace out)
    (rights : ∀ e ∈ trace, ∀ a ∈ e, CallAccess child (memoryEvent a))
    (p : Addr) (held : parent.protected p) (outside : ¬child.exclusive p) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step tick s out tag op rest fetched grants tail ih =>
    exact (ih (fun e present => rights e (List.mem_cons_of_mem _ present))).trans
      ((roots_operation_keeps (fun a seen => rights _ List.mem_cons_self a seen) p outside).trans
        (env.preserves tick s p held).symm)

structure RootsRun {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (firstEvents : List (List Access)) (m : Machine) (entry : CPU)
    (trace : List (List Access)) (actual : Machine) (out : CPU) : Prop where
  ran : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun (narrow env.schedule c.root_protected) firstEvents.length m entry trace actual out
  alive : StateAgrees actual out
  stable : SystemRegistersAgree m actual
  result : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Result c.native_roots out
  accesses : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (rootScope base s) (memoryEvent a)
  kept : ∀ p, (scope base s).protected p → ¬(rootScope base s).exclusive p → out.mem.cells p = entry.mem.cells p
  permission : ∀ a : Access, a.Within (scope base s).protected →
    a.permitted entry.mem = true → a.permitted out.mem = true

theorem FirstCall.schedule_roots {base : Addr} {s entry : CPU} {c : Invocation base s} {env : Environment base s}
    {before : List (List Access)} {m : Machine} (first : FirstCall c env before m entry)
    {serial : CPU} {trace : List (List Access)}
    (result : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Returned (rootsBase base) (rootView base s) serial 8192)
    (path : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedReplay (rootsBase base) (rootView base s) trace serial) :
    ∃ actual out, RootsRun c env before m entry trace actual out := by
  have rights := path.borrowed_accesses c.native_roots.borrowed.permissions
  obtain ⟨raw, physical, shape, _⟩ := path.restore (rootScope base s) (rootEntry base s) rfl
  let schedule := narrow env.schedule c.root_protected
  have agreement : BorrowAgreement (rootScope base s).protected (rootEntry base s) entry :=
    ⟨first.agreement.pc, first.agreement.registers,
      fun p h => first.agreement.memory p (c.root_protected p h)⟩
  obtain ⟨out, scheduled, final⟩ := physical.scheduled schedule before.length agreement
    (fun e present a hit => within_scope (rights e present a hit))
    (fun r i fits => .inl (c.root_code_held r i (by omega)))
  have code := physical_code (c := c) first.agreement
  have held p (hit : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeBytes (rootsBase base) p) : (rootScope base s).protected p := by
    obtain ⟨r, j, fit, rfl⟩ := hit
    exact .inl (c.root_code_held r j fit)
  obtain ⟨actual, positive, alive, system⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.scheduled_transfer_preserves_system scheduled code
      (physical_placement (c := c) env first.agreement) held (fun p h => env.ram p (c.root_protected p h)) rights
      (env.board.of_system first.stable) first.alive
  have regs (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r := by
    unfold CPU.reg
    rw [← final.registers, shape]
    rfl
  obtain ⟨gp, tp⟩ := physical.keeps_global_registers c.native_roots.code
  have keeps := roots_schedule_keeps scheduled rights
  refine ⟨actual, out, positive, alive, system,
    ⟨final.pc.symm.trans ((show raw.pc = serial.pc from by rw [shape]; rfl).trans result.pc), (regs _).trans result.stack, (regs _).trans result.status,
      fun i => (regs _).trans (result.saved i), (by unfold CPU.reg; rw [← final.registers]; exact gp), (by unfold CPU.reg; rw [← final.registers]; exact tp), ?_, ?_⟩,
    rights, keeps, roots_wider scheduled⟩
  · intro i hit
    have words := block_read_same (element ((rootEntry base s).reg 11#5) i)
      (element_valid c.native_roots.tableValid hit) (by rfl)
      (fun p inside => (final.memory p (.inr (.inr (element_contains c.native_roots.tableValid hit inside)))).symm)
    rw [words]
    have value := result.written i hit
    rw [shape] at value
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.view_register,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64, Crypto.P256.ModAdd.RISCV64.readLimbs,
      Crypto.P256.ModAdd.RISCV64.wordAt] using value
  · intro p held outside
    have parent := c.root_protected p held
    exact (keeps p parent outside).trans (first.agreement.memory p parent).symm

theorem FirstCall.run_roots {base : Addr} {s entry : CPU} {c : Invocation base s} {env : Environment base s}
    {before : List (List Access)} {m : Machine} (first : FirstCall c env before m entry) :
    ∃ trace actual out, RootsRun c env before m entry trace actual out ∧
      trace.length ≤ Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stepBound 8192 := by
  obtain ⟨_, result⟩ := Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.serial c.native_roots.borrowed
  obtain ⟨trace, bound, path⟩ := result.path
  obtain ⟨actual, out, run⟩ := first.schedule_roots result path
  exact ⟨trace, actual, out, run, bound⟩

end Crypto.Kzg.ExtendedCells.RISCV64
