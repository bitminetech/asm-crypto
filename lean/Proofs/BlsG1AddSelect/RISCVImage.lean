import Proofs.BlsG1Add.RISCVStandardRunSite

set_option autoImplicit false

namespace Crypto.BlsG1AddSelect.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsG1Add (riscvSelectInstructions)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm ScopedPermissions)
open Crypto.Baseline (BorrowScope)

abbrev Path (base : Addr) := Replay riscvSelectInstructions base

structure Placement (base : Addr) (s : CPU) : Prop where
  image : Loaded riscvSelectInstructions base s.mem
  exec : s.mem.canExec base (byteLength riscvSelectInstructions + 2) = true
  even : base.toNat % 2 = 0

private theorem Placement.grants {base : Addr} {s : CPU} (placed : Placement base s) :
    CodeGrants riscvSelectInstructions base s := by
  refine ⟨placed.even, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp placed.exec i (by omega)

private theorem Placement.advance {base : Addr} {s : CPU} (placed : Placement base s) (op : Op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) : Placement base (op.step s) := by
  refine ⟨?_,?_,placed.even⟩
  · intro i hi
    have pinned := (allPerm_true_iff _ _ _ _).mp placed.exec i (by omega)
    change (s.mem.perm (base + BitVec.ofNat 64 i)).x = true at pinned
    have untouched := op.protected_cell s (base + BitVec.ofNat 64 i) grants (by simp [pinned])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ untouched)).trans (placed.image i hi)
  · simpa only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)] using placed.exec

theorem Path.one {base : Addr} {s : CPU} (placed : Placement base s) {off : Nat} {ops : List Op}
    (checked : checkFragment riscvSelectInstructions off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (data : DataGrants ops s) :
    Path base s (observations ops s) (runDecoded ops s) :=
  fragment_replay checked pc placed.image placed.grants data

theorem Path.append {base : Addr} {s t u : CPU} {e f : List (List Access)}
    (head : Path base s e t) (tail : Path base t f u) : Path base s (e ++ f) u := by
  induction head with
  | nil => exact tail
  | step site grants _ ih => exact .step site grants (ih tail)

theorem Path.keeps_placed {base : Addr} {s t : CPU} {e : List (List Access)}
    (path : Path base s e t) (placed : Placement base s) : Placement base t := by
  induction path with
  | nil => exact placed
  | step _ grants _ ih => exact ih (placed.advance _ grants)

theorem Path.keeps_grant {base : Addr} {s t : CPU} {e : List (List Access)} (path : Path base s e t)
    (access : Access) (allowed : access.permitted s.mem = true) : access.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | step _ _ _ ih => exact ih (Op.permitted_after _ _ access allowed)

theorem Path.frame {base : Addr} {s t : CPU} {e : List (List Access)} {scope : BorrowScope}
    (path : Path base s e t) (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => exact ⟨authority,fun _ _ => rfl⟩
  | @step s _ op _ _ allowed _ ih =>
    obtain ⟨kept,frame⟩ := ih (authority.preserved (op.permissions s))
    refine ⟨kept,fun p outside => (frame p outside).trans ?_⟩
    apply op.protected_cell s p allowed
    cases permitted : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · exact False.elim (outside (authority.write p permitted))

end Crypto.BlsG1AddSelect.RISCV64
