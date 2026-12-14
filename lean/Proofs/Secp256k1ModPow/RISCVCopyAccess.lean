import Proofs.Secp256k1ModPow.RISCVCycle

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar copyPrefix transfer transfer_effect DataGrants dataGrants_append)

theorem allowed_after (op : Op) (s : CPU) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted (op.step s).mem = true := by
  cases op
  · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ s access allowed
  · exact allowed

theorem run_allowed_after (ops : List Op) (s : CPU) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted (run ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact allowed
  | cons op rest ih => exact ih _ (allowed_after op s access allowed)

theorem copy_keeps_register (s : CPU) (src dst : Reg) (fromOff toOff r w n : Nat)
    (dstKept : dst ≠ 5#5) (reg : Reg) (kept : reg ≠ 5#5) :
    (run (copyPrefix src dst fromOff toOff r w n) s).reg reg = s.reg reg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let before := copyPrefix src dst fromOff toOff r w n
    let next := run before s
    let one := transfer src dst (fromOff + 8 * n) (toOff + 8 * n) r w
    change (run (before ++ one) s).reg reg = _
    rw [show run (before ++ one) s = run one next from List.foldl_append]
    exact ((transfer_effect next src dst _ _ r w dstKept).2.2 reg kept).trans ih

private theorem transfer_data (s : CPU) (src dst : Reg) (fromOff toOff r w : Nat) (dstKept : dst ≠ 5#5)
    (read : (Access.read (s.reg src + BitVec.ofNat 64 fromOff) .double).permitted s.mem = true)
    (write : (Access.write (s.reg dst + BitVec.ofNat 64 toOff) .double).permitted s.mem = true) :
    DataGrants (transfer src dst fromOff toOff r w) s := by
  let next := (s.advance r).put 5 (s.mem.read64 (s.reg src + BitVec.ofNat 64 fromOff))
  have rA : (Access.read (s.reg src + BitVec.ofNat 64 fromOff) .double).permitted s.mem && true = true :=
    Bool.and_eq_true_iff.mpr ⟨read, rfl⟩
  refine ⟨rA, ?_, trivial⟩
  change (Access.write (next.reg dst + BitVec.ofNat 64 toOff) .double).permitted next.mem && true = true
  have same : next.reg dst = s.reg dst := by
    change ((s.advance r).put 5 _).reg dst = _
    rw [Crypto.RISCV64.reg_put]
    by_cases zero : dst = (0 : Reg)
    · rw [if_pos zero, zero, Crypto.RISCV64.reg_zero]
    · rw [if_neg zero, if_neg (show dst ≠ (5 : Reg) from dstKept), Crypto.RISCV64.reg_advance]
  rw [same, show next.mem = s.mem from rfl]
  exact Bool.and_eq_true_iff.mpr ⟨write, rfl⟩

theorem copy_data (s : CPU) (src dst : Reg) (fromOff toOff r w n : Nat)
    (srcKept : src ≠ 5#5) (dstKept : dst ≠ 5#5)
    (read : ∀ i < n, (Access.read (s.reg src + BitVec.ofNat 64 (fromOff + 8 * i)) .double).permitted s.mem = true)
    (write : ∀ i < n, (Access.write (s.reg dst + BitVec.ofNat 64 (toOff + 8 * i)) .double).permitted s.mem = true) :
    DataGrants (copyPrefix src dst fromOff toOff r w n) s := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    rw [copyPrefix, dataGrants_append]
    refine ⟨ih (fun i h => read i (by omega)) (fun i h => write i (by omega)), ?_⟩
    let before := copyPrefix src dst fromOff toOff r w n
    let u := run before s
    change DataGrants (transfer src dst (fromOff + 8 * n) (toOff + 8 * n) r w) u
    apply transfer_data u src dst _ _ r w dstKept
    · have srcSame : u.reg src = s.reg src := copy_keeps_register s src dst fromOff toOff r w n dstKept src srcKept
      rw [srcSame]
      exact run_allowed_after before s _ (read n (Nat.lt_succ_self _))
    · have dstSame : u.reg dst = s.reg dst := copy_keeps_register s src dst fromOff toOff r w n dstKept dst dstKept
      rw [dstSame]
      exact run_allowed_after before s _ (write n (Nat.lt_succ_self _))

end Crypto.Secp256k1.ModPow.RISCV64
