import Proofs.BlsFp2SignBit.RISCVStandardFold
import Proofs.BlsFp2Sgn0.RISCVImages

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op Replay CodeGrants DataGrants fragment_replay loaded)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (fold_step)

private abbrev runCore := Crypto.Poly1305.RISCV64.execute

def loopCode (n : Nat) : List Op := (List.replicate n foldLoop).flatten

theorem same_fold : foldLoop = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep := by decide +kernel

theorem same_loop (n : Nat) : loopCode n = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode n := by
  simp [loopCode, Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode, same_fold]

private theorem fold_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true) : DataGrants foldLoop s := by
  rw [same_fold]
  simp only [Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep, DataGrants, Crypto.X25519.Add.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, List.cons_append,
    List.nil_append, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil,
    Bool.and_true, true_and]
  change (Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem = true ∧ True
  rw [BitVec.add_zero, read]
  trivial

private theorem count_last (n : Nat) (fits : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change n + 1 = 1 ↔ n = 0
  omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem loop_native (base : Addr) (s : CPU) (n : Nat) (fit : n < 2 ^ 64)
    (pc : s.pc = base + 52#64) (count : s.reg 7#5 = BitVec.ofNat 64 n)
    (code : loaded prefixBytes base s) (grants : CodeGrants prefixBytes base s)
    (reads : ∀ i < n, (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    ∃ events, Replay prefixBytes base s (loopCode n) events (runCore (loopCode n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    have first : (Access.read (s.reg 29#5) .double).permitted s.mem = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reads 0 (by omega)
    obtain ⟨head, run⟩ := fragment_replay (bytes := prefixBytes) (base := base) (s := s) (off := 52)
      (ops := foldLoop) fold_checked pc code grants (fold_grants s first)
    have split : loopCode (n + 1) = foldLoop ++ loopCode n := by rfl
    rw [split]
    unfold runCore
    rw [Crypto.X25519.Add.RISCV64.execute_append]
    cases n with
    | zero => exact ⟨head ++ [], run.append (.nil _)⟩
    | succ left =>
      let next := runCore foldLoop s
      have effect := fold_step s
      rw [← same_fold] at effect
      change Crypto.BlsFp2SignBit.RISCV64.StandardCall.FoldFacts s next at effect
      have notLast : s.reg 7#5 ≠ 1#64 := by
        rw [count]
        exact fun h => (by omega : left + 1 ≠ 0) ((count_last _ fit).mp h)
      have nextPC : next.pc = base + 52#64 := by rw [effect.pc, if_neg notLast, pc]
      have nextCount : next.reg 7#5 = BitVec.ofNat 64 (left + 1) := by
        rw [effect.count, count, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have nextReads (i : Nat) (inside : i < left + 1) :
          (Access.read (next.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted next.mem = true := by
        rw [effect.memory, effect.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        have off : 8 + 8 * i = 8 * (i + 1) := by omega
        rw [off]
        exact reads (i + 1) (by omega)
      obtain ⟨nextCode, nextGrants⟩ := run.keeps_code code grants
      obtain ⟨tail, later⟩ := ih next (by omega) nextPC nextCount nextCode nextGrants nextReads
      exact ⟨head ++ tail, run.append later⟩

end Crypto.BlsFp2Sgn0.RISCV64
