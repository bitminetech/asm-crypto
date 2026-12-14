import Proofs.BlsFp12CyclotomicPow.RISCVNativePath
import Proofs.BlsFp12CyclotomicSquareStandard.RISCVEqual
import Proofs.BlsFp12MulStandard.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance)

def Op.registerTarget : Op → Option Reg
  | .core poly => (Crypto.AES128CTR.RISCV64.Op.core poly).registerTarget
  | .shiftRight dst _ _ => some dst
  | .branchNegative .. | .branchNonnegative .. => none

private def platformByte (bs : Array UInt8) : Bool :=
  (decodeChunk bs).any (fun op => untouched.all (fun r => decide (op.registerTarget ≠ some r)))

private theorem image_platform : riscvInstructions.all platformByte = true := by decide +kernel

theorem Op.keeps_platform (op : Op) (s : CPU) (r : Reg) (away : op.registerTarget ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core poly => exact (Crypto.AES128CTR.RISCV64.Op.core poly).keeps_register s r away
  | shiftRight dst src count =>
    have different : r ≠ dst := by intro e; subst r; exact away rfl
    by_cases z : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [Op.step, reg_put, reg_advance, different, z]
  | branchNegative | branchNonnegative => simp only [Op.step]; split <;> rfl

private theorem fetch_target {base : Addr} {s : CPU} {op : Op} (code : LinkedCodeLoaded base s.mem)
    (seen : fetch base s = some op) (r : Reg) (h : r ∈ untouched) : op.registerTarget ≠ some r := by
  let delta := (s.pc - base).toNat
  have here : s.pc = base + BitVec.ofNat 64 delta := by
    change s.pc = base + BitVec.ofNat 64 (s.pc - base).toNat
    rw [BitVec.ofNat_toNat]
    bv_omega
  cases atSite : decodeAt delta with
  | none =>
    unfold fetch at seen
    change (decodeAt delta >>= _) = some op at seen
    simp [atSite] at seen
  | some decoded =>
    have eq : op = decoded := Option.some.inj (seen.symm.trans
      (fetch_loaded code here (s.pc - base).isLt atSite))
    subst op
    obtain ⟨item⟩ := decoded_bytes atSite
    have mem : item.bytes ∈ riscvInstructions :=
      (congrArg (fun bs => item.bytes ∈ bs) item.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have safe := List.all_eq_true.mp image_platform _ mem
    unfold platformByte at safe
    rw [item.decoded] at safe
    have kept : untouched.all (fun r => decide (decoded.registerTarget ≠ some r)) = true := safe
    exact of_decide_eq_true (List.all_eq_true.mp kept r h)

private theorem LinkedReplay.platform {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events out) (code : LinkedCodeLoaded base s.mem)
    (r : Reg) (h : r ∈ untouched) : out.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step s out op events got allowed rest ih =>
    exact (ih (code.after_step allowed)).trans (op.keeps_platform s r (fetch_target code got r h))

theorem Path.fixed {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) (r : Reg) (h : r ∈ untouched) : out.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | wrapper image _ path _ ih => exact ih.trans (path.platform image r h)
  | square _ _ _ kept _ ih => exact ih.trans (kept r h)
  | multiply _ _ _ kept _ ih => exact ih.trans (kept r h)

theorem Path.platform {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) (r : Reg) (h : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
  apply run.fixed
  rcases h with rfl | rfl <;> decide

end Crypto.BlsFp12CyclotomicPow.RISCV64
