import Proofs.X25519.RISCV64SailPath
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (DecodedBytes)

theorem NativePath.borrowed {base : Addr} {s out : CPU} {events : List (List Access)} {scope : BorrowScope}
    (path : NativePath base s events out) (rights : ScopedPermissions scope s.mem) :
    ∀ event ∈ events, ∀ a ∈ event, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | @step s out events image off op site pc even grants tail ih =>
    intro event hit a access
    rcases List.mem_cons.mp hit with rfl | later
    · exact permitted_access_borrow rights a (List.all_eq_true.mp grants a access)
    · exact ih (rights.preserved (op.permissions s)) event later a access

set_option maxRecDepth 16384 in
private theorem platform_target {image : Image} {off : Nat} {op : Op} {r : Reg}
    (site : DecodedBytes image.decode Op.width image.bytes 0 off op) (held : r = 3#5 ∨ r = 4#5) :
    op.registerTarget ≠ some r := by
  have cert : image.bytes.all (fun bytes => match image.decode bytes with
      | none => false
      | some instruction => decide (instruction.registerTarget ≠ some r)) = true := by
    rcases held with rfl | rfl <;> cases image with
    | top => decide +kernel
    | leaf routine => cases routine <;> decide +kernel
  have member : site.bytes ∈ image.bytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have checked := List.all_eq_true.mp cert site.bytes member
  rw [site.decoded] at checked
  exact of_decide_eq_true checked

theorem NativePath.platform {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : NativePath base s events out) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    out.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @step s out events image off op site pc even grants tail ih =>
    exact ih.trans (op.keeps_register s r (platform_target site held))

end Crypto.X25519.Ladder.RISCV64
