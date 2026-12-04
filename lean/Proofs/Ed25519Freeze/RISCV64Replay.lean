import Proofs.Ed25519Freeze.RISCV64Code
import Proofs.Poly1305.RISCV64LeafPath

namespace Crypto.Ed25519.Freeze.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute LeafImage LeafGrants SameLeafAddresses Replay loaded
  checkLeafPath leaf_fragment leaf_fragment_public)

def leaf : LeafImage := ⟨riscvInstructions, 11#5, 10#5, 32, 32, .double⟩

set_option maxRecDepth 8192 in
theorem path_checked : checkLeafPath leaf 0 program = true := by decide +kernel

theorem path {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded riscvInstructions base s)
    (grants : LeafGrants leaf base s) :
    ∃ events, Replay riscvInstructions base s program events (execute program s) :=
  leaf_fragment leaf path_checked (by simpa using pc) code grants

theorem path_public {base : Addr} {s t outS outT : CPU} {left right : List (List Access)}
    (one : Replay riscvInstructions base s program left outS)
    (other : Replay riscvInstructions base t program right outT)
    (same : SameLeafAddresses leaf s t) : left = right :=
  leaf_fragment_public leaf one other same path_checked

def localClobbers : List Reg := [5, 6, 13, 14, 15, 16, 28, 29, 30, 31]

private def localTargets (op : Op) : Bool :=
  match op.target with
  | none => true
  | some r => localClobbers.contains r

private theorem execute_frame (ops : List Op) (s : CPU) (safe : ops.all localTargets = true)
    (r : Reg) (preserved : r ∉ localClobbers) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have avoids : op.target ≠ some r := by
      intro writes
      have included := safe.1
      simp only [localTargets, writes] at included
      exact preserved (List.contains_iff_mem.mp included)
    change (execute tail (op.step s)).reg r = s.reg r
    exact (ih _ safe.2).trans (op.keeps_register s r avoids)

set_option maxRecDepth 8192 in
theorem native_registers (s : CPU) (r : Reg) (preserved : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r :=
  execute_frame program s (by decide +kernel) r preserved

end Crypto.Ed25519.Freeze.RISCV64
