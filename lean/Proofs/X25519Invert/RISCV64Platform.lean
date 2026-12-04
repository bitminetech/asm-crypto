import Proofs.X25519Invert.RISCV64Linked
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.ARM64.Imported (address_reconstruct)

def Op.registerTarget : Op → Option Reg
  | .core op => op.registerTarget
  | .shiftRight dst .. => some dst

theorem Op.keeps_register (op : Op) (s : CPU) (r : Reg) (outside : op.registerTarget ≠ some r) :
    (op.step s).reg r = s.reg r := by
  cases op with
  | core op => exact op.keeps_register s r outside
  | shiftRight dst src count =>
    have distinct : r ≠ dst := fun h => outside (by rw [h]; rfl)
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [Op.step, Crypto.RISCV64.reg_put, distinct, zero]

set_option maxRecDepth 8192 in
private theorem Routine.keeps_platform (r : Routine) (reg : Reg) (platform : reg = 3#5 ∨ reg = 4#5)
    {off : Nat} {op : Op} (decoded : r.decode off = some op) : op.registerTarget ≠ some reg := by
  have cert : r.bytes.all (fun bytes => match decodeChunk bytes with
      | none => true
      | some instruction => decide (instruction.registerTarget ≠ some reg)) = true := by
    rcases platform with rfl | rfl <;> cases r <;> decide +kernel
  obtain ⟨site⟩ := r.decoded_bytes decoded
  have member : site.bytes ∈ r.bytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have checked := List.all_eq_true.mp cert site.bytes member
  rw [site.decoded] at checked
  exact of_decide_eq_true checked

theorem LinkedReplay.keeps_platform {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events out) (code : LinkedCodeLoaded base s.mem) (reg : Reg)
    (platform : reg = 3#5 ∨ reg = 4#5) : out.reg reg = s.reg reg := by
  induction run with
  | nil => rfl
  | @step s out r op events fetched grants _ ih =>
    let off := (s.pc - r.address base).toNat
    have decoded : r.decode off = some op := by
      cases result : r.decode off with
      | none =>
        change (r.decode off).bind _ = some op at fetched
        simp [result] at fetched
      | some expected =>
        have pc : s.pc = r.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
        exact (r.fetch_loaded code pc (BitVec.isLt _) result).symm.trans fetched
    exact (ih (code.after_step grants)).trans (op.keeps_register s reg (r.keeps_platform reg platform decoded))

end Crypto.X25519.Invert.RISCV64
