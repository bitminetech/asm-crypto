import Proofs.BlsFp12CyclotomicPow.RISCVWrapperSail
import Proofs.BlsFp12CyclotomicSquare.RISCVEqual
import Proofs.BlsFp12Mul.RISCVEqual

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

def squareAnchor (s : CPU) : CPU := {s with pc := s.pc + BitVec.ofInt 64 riscvSquareDelta}
def multiplyAnchor (s : CPU) : CPU := {s with pc := s.pc + BitVec.ofInt 64 riscvMultiplyDelta}

inductive Path (start : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Path start s [] s
  | wrapper {s mid out : CPU} {head rest : List (List Access)}
      (code : LinkedCodeLoaded start.pc s.mem)
      (exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true)
      (front : LinkedReplay start.pc s head mid) (tail : Path start mid rest out) :
      Path start s (head ++ rest) out
  | square {child s mid out : CPU} {head rest : List (List Access)}
      (atChild : child.pc = (squareAnchor start).pc)
      (code : BlsFp12CyclotomicSquare.RISCV64.Placed child s)
      (front : BlsFp12CyclotomicSquare.RISCV64.Path child s head mid)
      (tail : Path start mid rest out) : Path start s (head ++ rest) out
  | multiply {child s mid out : CPU} {head rest : List (List Access)}
      (atChild : child.pc = (multiplyAnchor start).pc)
      (code : BlsFp12Mul.RISCV64.Placed child s)
      (front : BlsFp12Mul.RISCV64.Path child s head mid)
      (tail : Path start mid rest out) : Path start s (head ++ rest) out

theorem Path.append {start s mid out : CPU} {head tail : List (List Access)}
    (front : Path start s head mid) (back : Path start mid tail out) :
    Path start s (head ++ tail) out := by
  induction front with
  | nil => exact back
  | wrapper code exec path _ ih => simpa only [List.append_assoc] using Path.wrapper code exec path (ih back)
  | square pc code path _ ih => simpa only [List.append_assoc] using Path.square pc code path (ih back)
  | multiply pc code path _ ih => simpa only [List.append_assoc] using Path.multiply pc code path (ih back)

theorem LinkedReplay.permissions {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s _ op _ _ _ _ ih => exact ih.trans (op.permissions s p)

private theorem scalar_permissions {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {events : List (List Access)} (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events out)
    (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s _ op _ _ _ _ ih => exact ih.trans (op.permissions s p)

theorem square_permissions {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12CyclotomicSquare.RISCV64.Path start s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (scalar_permissions head p)

theorem multiply_permissions {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12Mul.RISCV64.Path start s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (scalar_permissions head p)

theorem Path.permissions {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | wrapper _ _ head _ ih => exact ih.trans (head.permissions p)
  | square _ _ head _ ih => exact ih.trans (square_permissions head p)
  | multiply _ _ head _ ih => exact ih.trans (multiply_permissions head p)

theorem Op.granted (op : Op) (s : CPU) (access : Access) (h : access.permitted s.mem = true) :
    access.permitted (op.step s).mem = true := by
  cases op with
  | core poly => exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core poly) s access h
  | shiftRight => exact h
  | branchNegative | branchNonnegative => simp only [Op.step]; split <;> exact h

theorem LinkedReplay.granted {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events out) (access : Access) (h : access.permitted s.mem = true) :
    access.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | @step s _ op _ _ _ _ ih => exact ih (op.granted s access h)

theorem Path.granted {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) (access : Access) (h : access.permitted s.mem = true) :
    access.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | wrapper _ _ head _ ih => exact ih (head.granted access h)
  | square _ _ head _ ih => exact ih (head.permission access h)
  | multiply _ _ head _ ih => exact ih (head.permission access h)

theorem Path.borrowed_accesses {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) {scope : BorrowScope}
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | wrapper _ _ path _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with h | h
    · exact path.borrowed_accesses permissions e h
    · exact ih (permissions.preserved path.permissions) e h
  | square _ _ path _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with h | h
    · exact path.borrowed_accesses permissions e h
    · exact ih (permissions.preserved (square_permissions path)) e h
  | multiply _ _ path _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with h | h
    · exact path.borrowed_accesses permissions e h
    · exact ih (permissions.preserved (multiply_permissions path)) e h

structure Placement (start : CPU) (scope : BorrowScope) where
  wrapperHeld : ∀ j < byteLength riscvInstructions + 2, scope.protected (start.pc + BitVec.ofNat 64 j)
  wrapperRAM : RAMWindow start.pc (byteLength riscvInstructions + 2)
  packed : ∀ chunk ∈ riscvInstructions, ChunkPacked chunk
  squareHeld : ∀ child : CPU, child.pc = (squareAnchor start).pc →
    BlsFp12CyclotomicSquare.RISCV64.SailPlacement child scope
  multiplyHeld : ∀ child : CPU, child.pc = (multiplyAnchor start).pc →
    BlsFp12Mul.RISCV64.SailPlacement child scope
  data : ∀ p, scope.protected p → RAMWindow p 1

inductive SailPath (start : CPU) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath start env tick m s [] m s
  | wrapper {tick : Nat} {m n final : Machine} {s mid out : CPU} {head rest : List (List Access)}
      (front : SailRun env tick m s head n mid)
      (tail : SailPath start env (tick + head.length) n mid rest final out) :
      SailPath start env tick m s (head ++ rest) final out
  | square {tick : Nat} {m n final : Machine} {s mid out : CPU} {head rest : List (List Access)}
      (front : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s head n mid)
      (tail : SailPath start env (tick + head.length) n mid rest final out) :
      SailPath start env tick m s (head ++ rest) final out
  | multiply {tick : Nat} {m n final : Machine} {s mid out : CPU} {head rest : List (List Access)}
      (front : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s head n mid)
      (tail : SailPath start env (tick + head.length) n mid rest final out) :
      SailPath start env tick m s (head ++ rest) final out

private theorem wrapper_context {start s t : CPU} {scope : BorrowScope} (placement : Placement start scope)
    (agree : BorrowAgreement scope.protected s t)
    (loaded : LinkedCodeLoaded start.pc s.mem)
    (exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true) :
    LinkedCodeLoaded start.pc t.mem ∧ ChunkCodePlacement riscvInstructions start.pc t.mem := by
  have cells (i : Nat) (hi : i < byteLength riscvInstructions + 2) :=
    agree.memory _ (placement.wrapperHeld i hi)
  refine ⟨⟨?_, ?_⟩, ⟨placement.wrapperRAM, (canExec_cells_eq _ _ _ _ cells).symm.trans exec, placement.packed⟩⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells i (by omega)).symm)).trans (loaded.bytes i hi)
  · intro i hi
    have same := cells i (by omega)
    simp only [Arm64.Memory.perm, ← same]
    exact loaded.readOnly i hi

theorem Path.sail {start s serial scheduled : CPU} {events : List (List Access)} (call : Path start s events serial)
    {scope : BorrowScope} (placement : Placement start scope) (env : MemorySchedule scope.protected)
    (tick : Nat) (agree : BorrowAgreement scope.protected s scheduled)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m scheduled) :
    ∃ final out, SailPath start env tick m scheduled events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement scope.protected serial out := by
  induction call generalizing tick scheduled m with
  | nil => exact ⟨m, scheduled, .nil _ _ _, view, fun _ _ => rfl, agree⟩
  | @wrapper s mid out head rest loaded exec run _ ih =>
    have first (e : List Access) (he : e ∈ head) := rights e (List.mem_append_left _ he)
    have other (e : List Access) (he : e ∈ rest) := rights e (List.mem_append_right _ he)
    obtain ⟨actual, lifted, agreeMid⟩ := run.scheduled env tick agree
      (fun e he a ha => within_scope (first e he a ha)) (fun i h => placement.wrapperHeld i (by omega))
    obtain ⟨newLoaded, newCode⟩ := wrapper_context placement agree loaded exec
    obtain ⟨firstMachine, firstRun, firstView, firstSystem⟩ :=
      scheduled_transfer_preserves_system lifted newLoaded newCode placement.wrapperHeld placement.data first board view
    obtain ⟨lastMachine, result, lastRun, lastView, lastSystem, lastAgree⟩ :=
      ih (tick + head.length) agreeMid other (board.of_system firstSystem) firstView
    exact ⟨lastMachine, result, .wrapper firstRun lastRun, lastView, firstSystem.trans lastSystem, lastAgree⟩
  | @square child s mid out head rest pc loaded run _ ih =>
    have holds := placement.squareHeld child pc
    have first (e : List Access) (he : e ∈ head) := rights e (List.mem_append_left _ he)
    have other (e : List Access) (he : e ∈ rest) := rights e (List.mem_append_right _ he)
    obtain ⟨actual, lifted, agreeMid⟩ := run.scheduled env tick loaded holds.held agree first
    obtain ⟨firstMachine, firstRun, firstView, firstSystem⟩ := lifted.to_sail holds first board view
    obtain ⟨lastMachine, result, lastRun, lastView, lastSystem, lastAgree⟩ :=
      ih (tick + head.length) agreeMid other (board.of_system firstSystem) firstView
    exact ⟨lastMachine, result, .square firstRun lastRun, lastView, firstSystem.trans lastSystem, lastAgree⟩
  | @multiply child s mid out head rest pc loaded run _ ih =>
    have holds := placement.multiplyHeld child pc
    have first (e : List Access) (he : e ∈ head) := rights e (List.mem_append_left _ he)
    have other (e : List Access) (he : e ∈ rest) := rights e (List.mem_append_right _ he)
    obtain ⟨actual, lifted, agreeMid⟩ := run.scheduled env tick loaded holds.held agree first
    obtain ⟨firstMachine, firstRun, firstView, firstSystem⟩ := lifted.to_sail holds first board view
    obtain ⟨lastMachine, result, lastRun, lastView, lastSystem, lastAgree⟩ :=
      ih (tick + head.length) agreeMid other (board.of_system firstSystem) firstView
    exact ⟨lastMachine, result, .multiply firstRun lastRun, lastView, firstSystem.trans lastSystem, lastAgree⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
