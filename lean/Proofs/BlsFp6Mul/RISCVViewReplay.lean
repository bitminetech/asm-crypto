import Proofs.BlsFp6Mul.RISCVMemoryView

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory Width Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fetch)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)

@[simp] private theorem restrict_write8_eq (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v :=
  restrict_write8 scope m p v

@[simp] theorem view_regs (scope : BorrowScope) (s : CPU) : (view scope s).regs = s.regs := rfl
@[simp] theorem view_pc (scope : BorrowScope) (s : CPU) : (view scope s).pc = s.pc := rfl
@[simp] theorem view_mem (scope : BorrowScope) (s : CPU) : (view scope s).mem = restrictMem scope s.mem := rfl
@[simp] theorem view_register (scope : BorrowScope) (s : CPU) (r : Crypto.RISCV64.Reg) :
    (view scope s).reg r = s.reg r := rfl

private theorem scalar_view (scope : BorrowScope) (op : Crypto.RISCV64.Instruction) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  rcases op with ⟨op, width⟩
  cases op
  case load w d base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg]
  case store w r base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  case branch b x y off =>
    simp only [Crypto.RISCV64.Instruction.step, view_register]
    split <;> rfl
  all_goals rfl

theorem step_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_view scope i s
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord =>
    simp [Op.step, view, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  | setIfZero | xorImmediate => rfl
  | branchNonnegative =>
    simp only [Op.step, view_register]
    split <;> rfl

theorem accesses_view (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem fetch_view (scope : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) :
    fetch bytes base (view scope s) = fetch bytes base s := by
  unfold fetch
  simp only [view_pc, view_mem]
  congr 1
  funext i
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro o _
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (s.pc + BitVec.ofNat 64 o)) = _
  rw [restricted_read8]; rfl

private theorem permitted_lift (scope : BorrowScope) (m : Memory) (a : Access)
    (granted : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have rights := permitted_access_borrow (restricted_scope scope m) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, scope.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem width_store_outside (m : Memory) (addr p v : Addr) (w : Width)
    (outside : w.bytes ≤ (p - addr).toNat) : (w.store m addr v).cells p = m.cells p := by
  cases w with
  | byte =>
    apply Crypto.ARM64.Imported.cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at outside
  | word => exact Crypto.ARM64.Imported.write32_cells_outside _ _ _ _ outside
  | double => exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ outside

private theorem scalar_frame (scope : BorrowScope) (s : CPU) (i : Crypto.RISCV64.Instruction)
    (rights : ∀ a ∈ i.observations s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (i.step s).mem.cells p = s.mem.cells p := by
  rcases i with ⟨op, width⟩
  cases op <;> simp only [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write]
  case store w src base off =>
    let addr := s.reg base + off
    have allowed := rights (.write addr w) (by simp [Crypto.RISCV64.Instruction.observations,
      Crypto.RISCV64.Op.accesses, addr])
    apply width_store_outside
    by_contra! hit
    exact outside (allowed.2.1 _ ⟨(p - addr).toNat, hit,
      (Crypto.ARM64.Imported.address_reconstruct addr p).symm⟩)
  case branch => split <;> rfl

theorem op_frame (scope : BorrowScope) (s : CPU) (op : Op)
    (rights : ∀ a ∈ op.accesses s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar i => exact scalar_frame scope s i rights p outside
        | _ => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate => rfl
  | branchNonnegative => simp only [Op.step]; split <;> rfl

theorem restore_replay {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {small output : CPU} {events : List (List Access)}
    (path : Replay bytes base small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Replay bytes base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil =>
    exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out op events fetched allowed _ ih =>
    subst small
    rw [accesses_view, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Access.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => permitted_lift scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (step_view scope op actual)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (List.all_eq_true.mp allowed a h)
    rw [accesses_view]
    exact ⟨final, .step fetched broadened replay, same,
      fun p away => (untouched p away).trans (op_frame scope actual op rights p away)⟩

theorem restore_path {scope : BorrowScope} {start small output : CPU} {events : List (List Access)}
    (path : Path start small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Path start actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | segment image lead _ ih =>
    obtain ⟨mid, head, eq, changes⟩ := restore_replay lead actual seen
    obtain ⟨out, tail, final, remaining⟩ := ih mid eq
    exact ⟨out, .segment image head tail, final, fun p away => (remaining p away).trans (changes p away)⟩

end Crypto.BlsFp6Mul.RISCV64
