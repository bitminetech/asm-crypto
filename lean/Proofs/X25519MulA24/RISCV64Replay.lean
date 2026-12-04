import Proofs.X25519MulA24.RISCV64Serial

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute LeafGrants SameLeafAddresses Replay loaded
  leaf_fragment leaf_fragment_public)

theorem native_trace {base : Addr} {s : CPU} (pc : s.pc = base)
    (image : loaded instructions base s) (grants : LeafGrants leaf base s) :
    ∃ events, Replay instructions base s program events (execute program s) :=
  leaf_fragment leaf path_checked (by simpa using pc) image grants

theorem public_trace {base : Addr} {s t outS outT : CPU} {a b : List (List Access)}
    (first : Replay instructions base s program a outS)
    (second : Replay instructions base t program b outT) (same : SameLeafAddresses leaf s t) : a = b :=
  leaf_fragment_public leaf first second same path_checked

def localClobbers : List Reg := [5, 6, 13, 14, 15, 16, 17, 28]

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

set_option maxRecDepth 81108 in
theorem native_registers (s : CPU) (r : Reg) (preserved : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r :=
  execute_frame program s (by decide +kernel) r preserved

end Crypto.X25519.MulA24.RISCV64
