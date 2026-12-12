import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgRootsOfUnity.Shift

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64

def runCode (code : List Op) (s : CPU) : CPU := code.foldl (fun state op => op.step state) s

private theorem shr_power (k : Nat) (bound : k ≤ 32) :
    (BitVec.ofNat 64 (2 ^ k)) >>> (1 : Nat) = BitVec.ofNat 64 (if k = 0 then 0 else 2 ^ (k - 1)) := by
  have small : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]
  by_cases zero : k = 0
  · subst k
    decide
  · rw [if_neg zero, show k = k - 1 + 1 from by omega, Nat.pow_succ]
    have fit : 2 ^ (k - 1 + 1 - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt fit]
    simp

set_option maxRecDepth 8192 in
private theorem log_test_effect (s : CPU) :
    runCode logTest s =
      let next := (s.advance 4).put 6 (s.reg 6#5 >>> (1 : Nat))
      if s.reg 6#5 >>> (1 : Nat) = 0#64 then next.advance 8 else next.advance 4 := by
  simp (config := {decide := true}) [runCode, logTest, scalar, Crypto.X25519.Invert.RISCV64.scalar, Op.step, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Branch.taken, CPU.advance]

set_option maxRecDepth 8192 in
private theorem log_repeat_effect (s : CPU) :
    runCode logRepeat s = { (s.put 5 (s.reg 5#5 + 1#64)) with pc := s.pc - 8#64 } := by
  simp (config := {decide := true}) [runCode, logRepeat, scalar, Crypto.X25519.Invert.RISCV64.scalar, Op.step, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, BitVec.sub_eq_add_neg, BitVec.add_assoc]


private theorem log_test_zero (s : CPU) (shifted : s.reg 6#5 >>> (1 : Nat) = 0#64) :
    runCode logTest s = ((s.advance 4).put 6 0#64).advance 8 := by
  rw [log_test_effect]
  dsimp only
  rw [if_pos shifted, shifted]

attribute [local irreducible] runCode

def scanLog : Nat → CPU → CPU
  | 0, state => runCode logTest state
  | remaining + 1, state => scanLog remaining (runCode logRepeat (runCode logTest state))

structure LogResult (before after : CPU) (answer : Nat) : Prop where
  index : after.reg 5#5 = BitVec.ofNat 64 answer
  ended : after.reg 6#5 = 0#64
  pc : after.pc = before.pc + 12#64
  memory : after.mem = before.mem
  kept : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → after.reg r = before.reg r

structure LogRound (before after : CPU) (k accumulator : Nat) : Prop where
  index : after.reg 5#5 = BitVec.ofNat 64 (accumulator + 1)
  testPc : (runCode logTest before).pc = before.pc + 8#64
  remaining : after.reg 6#5 = BitVec.ofNat 64 (2 ^ k)
  pc : after.pc = before.pc
  memory : after.mem = before.mem
  kept : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → after.reg r = before.reg r

theorem zero_round (s : CPU) (accumulator : Nat) (power : s.reg 6#5 = 1#64)
    (index : s.reg 5#5 = BitVec.ofNat 64 accumulator) : LogResult s (scanLog 0 s) accumulator := by
  have shifted : s.reg 6#5 >>> (1 : Nat) = 0#64 := power.symm ▸ (rfl : (1#64 >>> (1 : Nat)) = 0#64)
  have terminal := log_test_zero s shifted
  change LogResult s (runCode logTest s) accumulator
  rw [terminal]
  refine ⟨by simpa using index, by simp, by simp [BitVec.add_assoc], rfl, ?_⟩
  intro r _ different
  by_cases zero : r = 0#5
  · subst r; simp; exact (reg_zero s).symm
  · simp [reg_put, zero, different]

theorem positive_round (s : CPU) (k accumulator : Nat) (bound : k + 1 ≤ 32)
    (power : s.reg 6#5 = BitVec.ofNat 64 (2 ^ (k + 1))) (index : s.reg 5#5 = BitVec.ofNat 64 accumulator) :
    LogRound s (runCode logRepeat (runCode logTest s)) k accumulator := by
  let head := runCode logTest s
  let next := runCode logRepeat head
  have shifted : s.reg 6#5 >>> (1 : Nat) = BitVec.ofNat 64 (2 ^ k) := by
    rw [power, shr_power _ bound, if_neg (by omega), Nat.succ_sub_one]
  have nonzeroWord : BitVec.ofNat 64 (2 ^ k) ≠ 0#64 := by
    have fit : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    intro zero
    have bad := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at bad
    exact (Nat.ne_of_gt (Nat.two_pow_pos k)) bad
  have headState : head = ((s.advance 4).put 6 (BitVec.ofNat 64 (2 ^ k))).advance 4 := by
    simp only [head, log_test_effect, shifted, if_neg nonzeroWord]
  have headRegister : head.reg 5#5 = BitVec.ofNat 64 accumulator := by
    rw [headState]
    simpa using index
  have headShift : head.reg 6#5 = BitVec.ofNat 64 (2 ^ k) := by rw [headState]; simp
  have headPc : head.pc = s.pc + 8#64 := by rw [headState]; simp [BitVec.add_assoc]
  have headMem : head.mem = s.mem := by rw [headState]; rfl
  have nextState : next = { (head.put 5 (head.reg 5#5 + 1#64)) with pc := head.pc - 8#64 } :=
    log_repeat_effect head
  refine ⟨?_, headPc, ?_, ?_, ?_, ?_⟩
  · change next.reg 5#5 = _
    rw [nextState]
    change (head.put 5 (head.reg 5#5 + 1#64)).reg 5#5 = _
    simp [headRegister, BitVec.ofNat_add]
  · change next.reg 6#5 = _
    rw [nextState]
    change (head.put 5 (head.reg 5#5 + 1#64)).reg 6#5 = _
    simpa using headShift
  · change next.pc = _
    rw [nextState]
    change head.pc - 8#64 = _
    rw [headPc, BitVec.add_sub_cancel]
  · change next.mem = _
    rw [nextState]
    exact headMem
  · intro r differentCounter differentShift
    change next.reg r = _
    rw [nextState]
    change (head.put 5#5 (head.reg 5#5 + 1#64)).reg r = _
    rw [headState]
    by_cases zero : r = 0#5
    · subst r; simp; exact (reg_zero s).symm
    · simp [reg_put, zero, differentCounter, differentShift]

inductive LogTrace : Nat → CPU → CPU → Prop where
  | last (s : CPU) : LogTrace 0 s (runCode logTest s)
  | more {k : Nat} {s t : CPU} (rest : LogTrace k (runCode logRepeat (runCode logTest s)) t) :
      LogTrace (k + 1) s t

set_option maxRecDepth 8192 in
theorem scan_log (s : CPU) (k accumulator : Nat) (bound : accumulator + k ≤ 32)
    (power : s.reg 6#5 = BitVec.ofNat 64 (2 ^ k)) (index : s.reg 5#5 = BitVec.ofNat 64 accumulator) :
    ∃ t, LogTrace k s t ∧ LogResult s t (accumulator + k) := by
  induction k generalizing s accumulator with
  | zero => exact ⟨_, .last s, zero_round s accumulator power index⟩
  | succ k ih =>
    let next := runCode logRepeat (runCode logTest s)
    have step : LogRound s next k accumulator := positive_round s k accumulator (by omega) power index
    obtain ⟨t, trace, rest⟩ := ih next (accumulator + 1) (by omega) step.remaining step.index
    have answer : accumulator + 1 + k = accumulator + (k + 1) := by omega
    refine ⟨t, .more trace, ?_, ?_, ?_, ?_, ?_⟩
    · exact rest.index.trans (congrArg (BitVec.ofNat 64) answer)
    · exact rest.ended
    · exact rest.pc.trans (congrArg (· + 12#64) step.pc)
    · exact rest.memory.trans step.memory
    · intro r nr5 nr6
      exact (rest.kept r nr5 nr6).trans (step.kept r nr5 nr6)

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
