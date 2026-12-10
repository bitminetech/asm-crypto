import Proofs.BlsFpFromBytes.RISCVStandardCode
import Proofs.KzgFrFromDigest.RISCVRead
namespace Crypto.BlsFpFromBytes.StandardRISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open AES128GHASH.RV64 (LoadRegs loadBE read_be_effect)

abbrev Lift := Crypto.AES128CTR.RISCV64.Op.core

private theorem lift_run (ops : List Op) (s : CPU) :
    AES128GHASH.RV64.runDecoded (ops.map Lift) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change AES128GHASH.RV64.runDecoded (tail.map Lift) (i.step s) = execute tail (i.step s)
    exact ih _

structure WordEffect (dest : Reg) (off : Nat) (s t : CPU) : Prop where
  word : t.reg dest = Crypto.Kzg.FrFromDigest.decodeWord s.mem (s.reg 10#5 + BitVec.ofNat 64 off)
  source : t.reg 10#5 = s.reg 10#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 74#64

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem decode_word_effect (s : CPU) (dest : Reg) (off : Nat)
    (layout : LoadRegs dest 10#5 31#5)
    (shape : (decodeWord dest off).map Lift = loadBE dest 10#5 31#5 (BitVec.ofNat 64 off)) :
    WordEffect dest off s (execute (decodeWord dest off) s) := by
  have result := read_be_effect s dest 10#5 31#5 (BitVec.ofNat 64 off) layout 7
  have listShape : AES128GHASH.RV64.loadStart dest 10#5 (BitVec.ofNat 64 off) ++
      AES128GHASH.RV64.loadSuffix dest 10#5 31#5 (BitVec.ofNat 64 off) 7 = (decodeWord dest off).map Lift :=
    shape.symm
  rw [listShape, lift_run] at result
  rcases result with ⟨word, ptr, mem, pc⟩
  exact ⟨word.trans (Crypto.Kzg.FrFromDigest.scalar_load_word _ _), ptr, mem, pc⟩


theorem decode_word_keeps (s : CPU) (dest r : Reg) (off : Nat)
    (safe : (decodeWord dest off).all (fun op => !(op.target == some r)) = true) :
    (execute (decodeWord dest off) s).reg r = s.reg r := by
  generalize decodeWord dest off = ops at safe ⊢
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at safe
    exact (ih (op.step s) safe.2).trans (op.keeps_register s r safe.1)


end Crypto.BlsFpFromBytes.StandardRISCV64
