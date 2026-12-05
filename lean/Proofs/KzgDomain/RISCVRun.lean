import Proofs.KzgDomain.RISCVFrame

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Routine codeArea LinkedCodeLoaded Op)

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
    (run : Crypto.Kzg.RootsOfUnity.RISCV64.LinkedSchedule base env tick s obs out)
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
  agreement : BorrowAgreement (scope base s).protected (rootEntry s) entry
  access : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)
  nativeTrace : trace = Crypto.X25519.Invert.RISCV64.observations rootFragment s
  permission : ∀ a : Access, a.Within (scope base s).protected → a.permitted s.mem = true → a.permitted entry.mem = true

theorem Invocation.first_call {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s) :
    ∃ trace actual entry, FirstCall c env trace actual entry := by
  have path := c.first
  have access := path.borrowed_accesses c.permissions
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
    (agreement : BorrowAgreement (scope base s).protected (rootEntry s) entry) :
    LinkedCodeLoaded (rootsBase base) entry.mem := by
  constructor
  · intro r j inside
    let p := r.address (rootsBase base) + BitVec.ofNat 64 j
    have held := c.root_code_held r j (by omega)
    have actual := agreement.memory p (.inl (c.root_share p held))
    have serial := c.root_view_agrees.memory p (.inl held)
    have memory := actual.symm.trans (serial.symm.trans (c.root_fixed held))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ memory)).trans (c.rootsBytes.bytes r j inside)
  · intro r j inside
    let p := r.address (rootsBase base) + BitVec.ofNat 64 j
    have held := c.root_code_held r j (by omega)
    have actual := agreement.memory p (.inl (c.root_share p held))
    have serial := c.root_view_agrees.memory p (.inl held)
    have memory := actual.symm.trans (serial.symm.trans (c.root_fixed held))
    change (((entry.mem.perm p).w && !(entry.mem.perm p).x) = false)
    have same : entry.mem.perm p = s.mem.perm p := by simp only [Arm64.Memory.perm, memory]
    rw [same]
    exact c.fixed_readonly (c.root_share p held)

private theorem physical_placement {base : Addr} {s entry : CPU} {c : Invocation base s}
    (env : Environment base s) (agreement : BorrowAgreement (scope base s).protected (rootEntry s) entry) (r : Routine) :
    ChunkCodePlacement r.bytes (r.address (rootsBase base)) entry.mem := by
  have actual j (fit : j < byteLength r.bytes + 2) :
      s.mem.cells (r.address (rootsBase base) + BitVec.ofNat 64 j) =
        entry.mem.cells (r.address (rootsBase base) + BitVec.ofNat 64 j) := by
    let p := r.address (rootsBase base) + BitVec.ofNat 64 j
    have held := c.root_code_held r j fit
    exact (c.root_fixed held).symm.trans
      ((c.root_view_agrees.memory p (.inl held)).trans (agreement.memory p (.inl (c.root_share p held))))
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
    | core inner => exact core_frame scope s inner rights p outside

theorem roots_schedule_keeps {base : Addr} {parent child : BorrowScope} {env : MemorySchedule parent.protected}
    {subset : ∀ p, child.protected p → parent.protected p} {tick : Nat} {s out : CPU} {trace : List (List Access)}
    (path : Crypto.Kzg.RootsOfUnity.RISCV64.LinkedSchedule base (narrow env subset) tick s trace out)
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
  ran : Crypto.Kzg.RootsOfUnity.RISCV64.SailRun (narrow env.schedule c.root_protected) firstEvents.length m entry trace actual out
  alive : StateAgrees actual out
  stable : SystemRegistersAgree m actual
  result : Crypto.Kzg.RootsOfUnity.RISCV64.Result c.native_roots out
  accesses : ∀ e ∈ trace, ∀ a ∈ e, CallAccess (rootScope base s) (memoryEvent a)
  kept : ∀ p, (scope base s).protected p → ¬(rootScope base s).exclusive p → out.mem.cells p = entry.mem.cells p
  permission : ∀ a : Access, a.Within (rootScope base s).protected →
    a.permitted entry.mem = true → a.permitted out.mem = true

theorem FirstCall.schedule_roots {base : Addr} {s entry : CPU} {c : Invocation base s} {env : Environment base s}
    {before : List (List Access)} {m : Machine} (first : FirstCall c env before m entry)
    {serial : CPU} {trace : List (List Access)}
    (result : Crypto.Kzg.RootsOfUnity.RISCV64.Returned (rootsBase base) (rootView base s) serial 4096)
    (path : Crypto.Kzg.RootsOfUnity.RISCV64.LinkedReplay (rootsBase base) (rootView base s) trace serial) :
    ∃ actual out, RootsRun c env before m entry trace actual out := by
  have rights := path.borrowed_accesses c.native_roots.permissions
  let schedule := narrow env.schedule c.root_protected
  have agreement : BorrowAgreement (rootScope base s).protected (rootView base s) entry := by
    exact ⟨c.root_view_agrees.pc.trans first.agreement.pc, c.root_view_agrees.registers.trans first.agreement.registers,
      fun p h => (c.root_view_agrees.memory p h).trans (first.agreement.memory p (c.root_protected p h))⟩
  obtain ⟨out, scheduled, final⟩ := path.scheduled schedule before.length agreement
    (fun e present a hit => within_scope (rights e present a hit))
    (fun r i fits => .inl (c.root_code_held r i (by omega)))
  have code := physical_code (c := c) first.agreement
  have held p (hit : Crypto.Kzg.RootsOfUnity.RISCV64.codeBytes (rootsBase base) p) : (rootScope base s).protected p := by
    obtain ⟨r, j, fit, rfl⟩ := hit
    exact .inl (c.root_code_held r j fit)
  obtain ⟨actual, positive, alive, system⟩ :=
    Crypto.Kzg.RootsOfUnity.RISCV64.scheduled_transfer_preserves_system scheduled code
      (physical_placement (c := c) env first.agreement) held (fun p h => env.ram p (c.root_protected p h)) rights
      (env.board.of_system first.stable) first.alive
  exact ⟨actual, out, positive, alive, system,
    Crypto.Kzg.RootsOfUnity.RISCV64.result_of_schedule c.native_roots path result final,
    rights, roots_schedule_keeps scheduled rights, roots_permission scheduled⟩

theorem FirstCall.run_roots {base : Addr} {s entry : CPU} {c : Invocation base s} {env : Environment base s}
    {before : List (List Access)} {m : Machine} (first : FirstCall c env before m entry) :
    ∃ trace actual out, RootsRun c env before m entry trace actual out ∧
      trace.length ≤ Crypto.Kzg.RootsOfUnity.RISCV64.stepBound 4096 := by
  obtain ⟨_, result⟩ := Crypto.Kzg.RootsOfUnity.RISCV64.serial c.native_roots
  obtain ⟨trace, bound, path⟩ := result.path
  obtain ⟨actual, out, run⟩ := first.schedule_roots result path
  exact ⟨trace, actual, out, run, bound⟩

end Crypto.Kzg.Domain.RISCV64
