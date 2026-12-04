import Proofs.AES128GHASH.RISCV64.LoadBE
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (Op)

private theorem append_keeps (d base temp r : Reg) (off : Addr)
    (dst : r ≠ d) (tmp : r ≠ temp) :
    ∀ op ∈ appendByteCode d base temp off, op.registerTarget ≠ some r := by
  intro op present
  change op ∈ [_, _, _] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact fun eq => dst (Option.some.inj eq).symm
  · exact fun eq => tmp (Option.some.inj eq).symm
  · exact fun eq => dst (Option.some.inj eq).symm

private theorem suffix_keeps (d base temp r : Reg) (off : Addr) (n : Nat)
    (dst : r ≠ d) (tmp : r ≠ temp) :
    ∀ op ∈ loadSuffix d base temp off n, op.registerTarget ≠ some r := by
  induction n with
  | zero => simp [loadSuffix]
  | succ n ih =>
    intro op present
    rw [loadSuffix, List.mem_append] at present
    exact present.elim (ih op) (append_keeps d base temp r _ dst tmp op)

theorem load_be_keeps (s : CPU) (d base temp r : Reg) (off : Addr)
    (dst : r ≠ d) (tmp : r ≠ temp) :
    (runDecoded (loadBE d base temp off) s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op present
  rw [loadBE, List.mem_append] at present
  rcases present with start | suffix
  · change op ∈ [_] at start
    rw [List.mem_singleton] at start
    subst op
    exact fun eq => dst (Option.some.inj eq).symm
  · exact suffix_keeps d base temp r off 7 dst tmp op suffix

#print axioms load_be_keeps
end AES128GHASH.RV64
