import Proofs.KzgBitReversal.RISCV64Serial
import Proofs.Poly1305.RISCV64Fragments
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants DataGrants checkFragment fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64)

structure WordAccess (m : Arm64.Memory) (p : Addr) : Prop where
  align : p.toNat % 8 = 0
  read : m.canRead p 8 = true
  write : m.canWrite p 8 = true

theorem WordAccess.after_store {m : Arm64.Memory} {p : Addr} (grant : WordAccess m p)
    (dst value : Addr) : WordAccess (m.write64 dst value) p :=
  ⟨grant.align, canRead_write64 _ _ _ _ _ grant.read,
    by simpa only [canWrite_write64] using grant.write⟩

theorem WordAccess.after_exchange {m : Arm64.Memory} {p : Addr} (grant : WordAccess m p)
    (a b : Addr) : WordAccess (exchanged m a b) p :=
  (grant.after_store a _).after_store b _

def GrantPairs (s : CPU) (n : Nat) : Prop :=
  ∀ j < n, WordAccess s.mem (s.reg 15#5 + BitVec.ofNat 64 (8 * j)) ∧
    WordAccess s.mem (s.reg 16#5 + BitVec.ofNat 64 (8 * j))

private theorem exchange_checked : checkFragment riscvInstructions 66 exchange = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem data_grants (s : CPU) (left : WordAccess s.mem (s.reg 15#5))
    (right : WordAccess s.mem (s.reg 16#5)) : DataGrants exchange s := by
  have readLeft := left.read
  have readRight := right.read
  have writeLeft := left.write
  have writeRight := right.write
  have alignLeft := left.align
  have alignRight := right.align
  simp (config := {decide := true}) [exchange, DataGrants, Op.step, Op.accesses, Crypto.X25519.Add.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, Access.permitted, Crypto.RISCV64.Width.bytes,
    readLeft, readRight, writeLeft, writeRight, alignLeft, alignRight]

private theorem count_sub (n : Nat) :
    BitVec.ofNat 64 (8 * (n + 1)) - 8#64 = BitVec.ofNat 64 (8 * n) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem next_addr (p : Addr) (j : Nat) :
    p + 8 + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  exact congrArg (p + ·) (BitVec.add_comm _ _)

theorem exchange_replay {base : Addr} (n : Nat) (s : CPU)
    (pc : s.pc = base + 66#64) (code : loaded riscvInstructions base s)
    (executable : CodeGrants riscvInstructions base s) (fits : 8 * n < 2 ^ 64)
    (count : s.reg 28#5 = BitVec.ofNat 64 (8 * n)) (grants : GrantPairs s n) :
    ∃ events, Replay riscvInstructions base s (exchangeCode n) events (execute (exchangeCode n) s) ∧
      loaded riscvInstructions base (execute (exchangeCode n) s) ∧
      CodeGrants riscvInstructions base (execute (exchangeCode n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s, code, executable⟩
  | succ n ih =>
    let next := execute exchange s
    obtain ⟨l, r⟩ := grants 0 (by omega)
    change WordAccess s.mem (s.reg 15#5 + 0#64) at l
    change WordAccess s.mem (s.reg 16#5 + 0#64) at r
    rw [BitVec.add_zero] at l r
    obtain ⟨events, one⟩ := fragment_replay exchange_checked pc code executable (data_grants s l r)
    obtain ⟨nextCode, nextExec⟩ := one.keeps_code code executable
    obtain ⟨memory, left, right, remaining, nextPC⟩ := exchange_effect s
    cases n with
    | zero =>
      exact ⟨events, by simpa only [exchangeCode, List.append_nil] using one,
        by simpa only [exchangeCode, List.append_nil] using nextCode,
        by simpa only [exchangeCode, List.append_nil] using nextExec⟩
    | succ n =>
      have location : next.pc = base + 66#64 := by
        have no : s.reg 28#5 ≠ 8#64 := by
          rw [count]
          exact mt (last_exchange (n + 1) fits).mp (Nat.succ_ne_zero n)
        change next.pc = (if s.reg 28#5 = 8#64 then s.pc + 26 else s.pc) at nextPC
        rwa [if_neg no, pc] at nextPC
      have leftCount : next.reg 28#5 = BitVec.ofNat 64 (8 * (n + 1)) :=
        remaining.trans ((congrArg (· - 8#64) count).trans (count_sub (n + 1)))
      have still : GrantPairs next (n + 1) := by
        intro j inside
        obtain ⟨a, b⟩ := grants (j + 1) (by omega)
        constructor
        · rw [memory, left, next_addr]
          exact a.after_exchange _ _
        · rw [memory, right, next_addr]
          exact b.after_exchange _ _
      obtain ⟨_, tail, finishCode, finishExec⟩ := ih next location nextCode nextExec (by omega) leftCount still
      rw [exchangeCode, execute_append]
      exact ⟨_, one.append tail, finishCode, finishExec⟩

end Crypto.KzgBitReversal.RISCV64
