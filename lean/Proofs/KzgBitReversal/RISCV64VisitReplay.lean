import Proofs.KzgBitReversal.RISCV64ScalarReplay

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

def ArenaGrants (base : Addr) (bits stride : Nat) (m : Arm64.Memory) : Prop :=
  ∀ (i : Index bits) j, j < stride / 8 →
    WordAccess m (base + BitVec.ofNat 64 (i.val * stride + 8 * j))

theorem WordAccess.after_exchange_loop {m : Arm64.Memory} {p : Addr} (grant : WordAccess m p)
    (n : Nat) (a b : Addr) : WordAccess (exchangeMemory n m a b) p := by
  induction n generalizing m a b with
  | zero => exact grant
  | succ n ih => exact ih (grant.after_exchange a b) (a + 8) (b + 8)

private theorem regs_same {s t : CPU} (same : s.regs = t.regs) (r : Reg) : s.reg r = t.reg r := by
  simp only [Crypto.RISCV64.CPU.reg, same]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem visit_replay {base : Addr} {bits stride : Nat} (s : CPU) (i : Index bits)
    (start : s.pc = base + 22#64) (image : loaded riscvInstructions base s)
    (executable : CodeGrants riscvInstructions base s) (fits : bits < 64)
    (strideFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (ready : VisitReady stride i s) (allowed : ArenaGrants (s.reg 10#5) bits stride s.mem) :
    let out := execute (visitCode stride i) s
    ∃ events, Replay riscvInstructions base s (visitCode stride i) events out ∧
      loaded riscvInstructions base out ∧ CodeGrants riscvInstructions base out ∧
      ArenaGrants (s.reg 10#5) bits stride out.mem := by
  let entered := execute setupReverse s
  let flipped := runReverse bits entered
  let compared := paired.step flipped
  obtain ⟨setupPC, source, count, zero, setupMem⟩ := setup_reverse s
  have atReverse : entered.pc = base + 28#64 := by
    rw [setupPC, start, BitVec.add_assoc]
    rfl
  obtain ⟨_, setup⟩ := fragment_replay setup_reverse_checked start image executable (setup_reverse_without_data s)
  obtain ⟨loadedSetup, grantsSetup⟩ := setup.keeps_code image executable
  obtain ⟨_, reverse⟩ := reverse_replay bits entered atReverse loadedSetup grantsSetup (by omega)
    (count.trans ready.count)
  obtain ⟨loadedReverse, grantsReverse⟩ := reverse.keeps_code loadedSetup grantsSetup
  have reversedResult := run_reverse bits entered (by omega) (count.trans ready.count)
  have atPair : flipped.pc = base + 48#64 := by
    rw [reversedResult.pc, atReverse, BitVec.add_assoc]
    rfl
  obtain ⟨_, pair⟩ := fragment_replay paired_checked atPair loadedReverse grantsReverse
    (paired_without_data flipped)
  obtain ⟨pairLoaded, pairExec⟩ := pair.keeps_code loadedReverse grantsReverse
  obtain ⟨pairPC, pairRegs, pairMem⟩ := paired_effect flipped
  have memPair : compared.mem = s.mem := pairMem.trans (reversedResult.memory.trans setupMem)
  have revWord : flipped.reg 17#5 = BitVec.ofNat 64 (reversed bits i).val := by
    rw [reversedResult.value, source, ready.index, zero]
    change reverseWordLoop bits (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 0) = _
    rw [reverse_word_loop bits i.val 0, reverseLoop_reference]
    exact i.isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) fits)
  by_cases swaps : i.val < (reversed bits i).val
  · have publicRegister (r : Reg) (selected : r = 10#5 ∨ r = 12#5 ∨ r = 14#5) :
        flipped.reg r = s.reg r := by
      rcases selected with rfl | rfl | rfl <;>
        rw [reverse_register_frame _ _ _ (by decide), setup_reverse_frame _ _ (by decide)]
    have goes : (flipped.reg 14#5).toNat < (flipped.reg 17#5).toNat := by
      have bound : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) fits
      rw [publicRegister 14#5 (by simp), ready.index, revWord, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (i.isLt.trans bound), Nat.mod_eq_of_lt ((reversed bits i).isLt.trans bound)]
      exact swaps
    have atAddresses : compared.pc = base + 52#64 := by rw [pairPC, if_pos goes, atPair, BitVec.add_assoc]; rfl
    let positioned := execute addresses compared
    obtain ⟨_, locate⟩ := fragment_replay addresses_checked atAddresses pairLoaded pairExec
      (addresses_without_data compared)
    obtain ⟨loadedAddresses, executableAddresses⟩ := locate.keeps_code pairLoaded pairExec
    obtain ⟨posPC, left, right, count, posMem⟩ := addresses_effect compared
    have publicPair (r : Reg) (selected : r = 10#5 ∨ r = 12#5 ∨ r = 14#5) :
        compared.reg r = s.reg r :=
      (regs_same pairRegs r).trans (publicRegister r selected)
    have left' : positioned.reg 15#5 = s.reg 10#5 + BitVec.ofNat 64 (i.val * stride) := by
      rw [left, publicPair 10#5 (by simp), publicPair 14#5 (by simp), publicPair 12#5 (by simp),
        ready.index, ready.strideReg, BitVec.ofNat_mul]
    have right' : positioned.reg 16#5 =
        s.reg 10#5 + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
      rw [right, publicPair 10#5 (by simp), regs_same pairRegs 17#5, revWord,
        publicPair 12#5 (by simp), ready.strideReg, BitVec.ofNat_mul]
    have atExchange : positioned.pc = base + 66#64 := by rw [posPC, atAddresses, BitVec.add_assoc]; rfl
    have data : GrantPairs positioned (stride / 8) := by
      intro j inside
      rw [left', right', posMem, memPair, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ⟨allowed i j inside, allowed (reversed bits i) j inside⟩
    have counter : positioned.reg 28#5 = BitVec.ofNat 64 (8 * (stride / 8)) := by
      rw [count, publicPair 12#5 (by simp), ready.strideReg, show 8 * (stride / 8) = stride by omega]
    obtain ⟨_, modify, finalLoaded, finalExec⟩ := exchange_replay (stride / 8) positioned atExchange
      loadedAddresses executableAddresses (by omega) counter data
    have effect := exchange_loop (stride / 8) positioned (by omega) counter
    have stable : ArenaGrants (s.reg 10#5) bits stride (execute (exchangeCode (stride / 8)) positioned).mem := by
      intro row pos inside
      rw [effect.memory, posMem, memPair]
      exact (allowed row pos inside).after_exchange_loop _ _ _
    dsimp only
    rw [visitCode, if_pos swaps, execute_append, execute_append, execute_append, execute_append, execute_loop_code]
    exact ⟨_, ((setup.append reverse).append pair).append (locate.append modify), finalLoaded, finalExec, stable⟩
  · dsimp only
    rw [visitCode, if_neg swaps, List.append_nil, execute_append, execute_append, execute_loop_code]
    exact ⟨_, (setup.append reverse).append pair, pairLoaded, pairExec, by change ArenaGrants (s.reg 10#5) bits stride compared.mem; rwa [memPair]⟩

end Crypto.KzgBitReversal.RISCV64
