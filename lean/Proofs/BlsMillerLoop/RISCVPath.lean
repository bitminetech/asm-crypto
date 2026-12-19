import Proofs.BlsMillerLoop.RISCVEmbed
import Proofs.BlsMillerLoop.RISCVReplay
import Proofs.BlsFp12Square.RISCVFullPath
import Proofs.BlsFp12MulLineStandard.RISCVFullPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Addr BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm ScopedPermissions)
open Crypto.BlsMillerLoop.Image (riscvInstructions)

abbrev Trace := List (List Crypto.RISCV64.Access)

/-- Every child segment is indexed by the image supplying the fetch.
    The wrapper uses the larger instruction type that includes SRL and BLT. -/
inductive Path (start : CPU) : CPU → Trace → CPU → Prop where
  | nil (s : CPU) : Path start s [] s
  | wrapper {s t : CPU} {es : Trace} (run : LinkedReplay start.pc s es t) : Path start s es t
  | child {s t : CPU} {es : Trace} (i : Piece) (other : i ≠ .wrapper)
      (run : Replay i.bytes (i.addr start) s es t) : Path start s es t
  | append {s u t : CPU} {xs ys : Trace}
      (a : Path start s xs u) (b : Path start u ys t) : Path start s (xs ++ ys) t

variable {start s t child : CPU} {es : Trace} {add : Bool}

theorem lift_point (pc : child.pc = stepBase add start.pc)
    (h : BlsMiller.RISCV64.Path add child s es t) : Path start s es t := by
  induction h with
  | nil => exact .nil _
  | segment i run _ ih =>
    rw [point_address pc] at run
    exact .append (.child (.point add i) (by intro bad; cases bad) run) ih

theorem lift_square (pc : child.pc = squareBase start.pc)
    (h : BlsFp12Square.RISCV64.FullPath child s es t) : Path start s es t := by
  induction h with
  | nil => exact .nil _
  | @segment i _ _ _ run =>
    rw [square_address pc] at run
    exact .child (.square i) (by intro bad; cases bad) run
  | append _ _ left right => exact left.append right

theorem lift_line (pc : child.pc = lineBase start.pc)
    (h : BlsFp12MulLineStandard.RISCV64.FullPath child s es t) : Path start s es t := by
  induction h with
  | nil => exact .nil _
  | @segment i _ _ _ run =>
    rw [line_address pc] at run
    exact .child (.line i) (by intro bad; cases bad) run
  | append _ _ left right => exact left.append right

structure Mapped (start s : CPU) : Prop where
  image : ∀ i : Piece, Loaded i.bytes (i.addr start) s.mem
  exec : ∀ i : Piece, s.mem.canExec (i.addr start) (byteLength i.bytes + 2) = true
  even : ∀ i : Piece, (i.addr start).toNat % 2 = 0

theorem Mapped.wrapper (m : Mapped start s) : Placed start s := by
  refine ⟨⟨m.image .wrapper,?_⟩,m.exec .wrapper,m.even .wrapper⟩
  intro j hj
  have x : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true := m.exec .wrapper
  have allowed := (allPerm_true_iff _ _ _ _).mp x j (by omega)
  change (s.mem.perm (start.pc + BitVec.ofNat 64 j)).x = true at allowed
  simp [allowed]

theorem Mapped.point (m : Mapped start s) (pc : child.pc = stepBase add start.pc) :
    BlsMiller.RISCV64.Placed add child s := by
  constructor <;> intro i <;> rw [point_address pc]
  · exact m.image _
  · exact m.exec _
  · exact m.even _

theorem Mapped.advance (m : Mapped start s) (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (stable : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = false → t.mem.cells p = s.mem.cells p) :
    Mapped start t := by
  refine ⟨?_,?_,m.even⟩
  · intro i j hj
    have pinned := (allPerm_true_iff _ _ _ _).mp (m.exec i) j (by omega)
    change (s.mem.perm (i.addr start + BitVec.ofNat 64 j)).x = true at pinned
    have keep := stable (i.addr start + BitVec.ofNat 64 j) (by simp [pinned])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ keep)).trans (m.image i j hj)
  · intro i
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm perm (·.x)]
    exact m.exec i

theorem Path.mapped (h : Path start s es t) (m : Mapped start s) : Mapped start t := by
  induction h with
  | nil => exact m
  | append _ _ left right => exact right (left m)
  | wrapper run =>
    induction run with
    | nil => exact m
    | @step s _ op _ _ g _ ih => exact ih (m.advance (op.permissions s) (fun p => op.protected_cell s p g))
  | child _ _ run =>
    induction run with
    | nil => exact m
    | @step s _ op _ _ g _ ih => exact ih (m.advance (op.permissions s) (fun p => op.protected_cell s p g))

theorem Path.permissions (h : Path start s es t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction h with
  | nil => rfl
  | append _ _ left right => exact right.trans left
  | wrapper run =>
    induction run with
    | nil => rfl
    | @step s _ op _ _ _ _ ih => exact ih.trans (op.permissions s p)
  | child _ _ run =>
    induction run with
    | nil => rfl
    | @step s _ op _ _ _ _ ih => exact ih.trans (op.permissions s p)

theorem Path.borrowed (h : Path start s es t) {scope : BorrowScope}
    (rights : ScopedPermissions scope s.mem) :
    ∀ e ∈ es, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction h with
  | nil => simp
  | wrapper run => exact run.borrowed_accesses rights
  | child _ _ run => exact run.borrowed_accesses rights
  | append a _ left right =>
    intro e he
    exact (List.mem_append.mp he).elim (left rights e) (right (rights.preserved a.permissions) e)

#print axioms lift_point
#print axioms lift_square
#print axioms lift_line
#print axioms Mapped.wrapper
#print axioms Mapped.point
#print axioms Mapped.advance
#print axioms Path.mapped
#print axioms Path.permissions
#print axioms Path.borrowed

end Crypto.BlsMillerLoop.RISCV64
