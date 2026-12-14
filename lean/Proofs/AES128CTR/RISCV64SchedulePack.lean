import Proofs.AES128CTR.RISCV64RawLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def scheduleReset : Op := scalar (.addi 19 0 0) 2

def scheduleLoad : List Op :=
  [scalar (.slli 5 19 4) 4, scalar (.add 5 5 2) 2, scalar (.load .double 6 5 0) 4,
    scalar (.load .double 7 5 8) 4, scalar (.slli 10 19 6) 4, scalar (.add 10 10 18) 2]

def scheduleCopy : List Op := (List.range 8).map fun i =>
  scalar (.store .double (if i % 2 = 0 then 6 else 7) 10 (BitVec.ofNat 64 (8 * i))) 4

def scheduleMode : List Op := bitsliceDirectionArgument 0x19a#64
def scheduleCall : Op := aesCall 0x2ca#64

def scheduleLatch : List Op :=
  [scalar (.addi 19 19 1) 2, scalar (.addi 6 0 11) 2, scalar (.branch .ltu 19 6 (-68#64)) 4]

set_option maxRecDepth 8192 in
theorem expand_schedule_code_bound :
    expandInstructions[64]?.bind decodeChunk = some scheduleReset ∧
    ((expandInstructions.drop 65).take 20).mapM decodeChunk =
      some (scheduleLoad ++ scheduleCopy ++ scheduleMode ++ [scheduleCall] ++ scheduleLatch) := by
  decide +kernel

def scheduleSource (s : CPU) : BitVec 64 := s.reg 2#5 + (s.reg 19#5 <<< 4)
def scheduleSlot (s : CPU) : BitVec 64 := s.reg 18#5 + (s.reg 19#5 <<< 6)
def scheduleLanes (s : CPU) (i : Nat) : BitVec 64 :=
  s.mem.read64 (scheduleSource s + BitVec.ofNat 64 (8 * (i % 2)))

theorem stage_schedule_load_effect (s : CPU) :
    let out := runDecoded scheduleLoad s
    out.reg 6#5 = s.mem.read64 (scheduleSource s) ∧ out.reg 7#5 = s.mem.read64 (scheduleSource s + 8#64) ∧
    out.reg 10#5 = scheduleSlot s ∧ out.mem = s.mem ∧ out.pc = s.pc + 20#64 ∧
    (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → out.reg r = s.reg r) := by
  have keep (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5) (d : r ≠ 10#5) :
      (runDecoded scheduleLoad s).reg r = s.reg r := by
    apply run_keeps_register
    simp only [scheduleLoad, List.mem_cons, List.not_mem_nil, or_false]
    intro op present
    rcases present with h | h | h | h | h | h <;> subst op
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => b (Option.some.inj h).symm
    · exact fun h => c (Option.some.inj h).symm
    · exact fun h => d (Option.some.inj h).symm
    · exact fun h => d (Option.some.inj h).symm
  refine ⟨?_, ?_, ?_, rfl, ?_, keep⟩
  all_goals
    simp (config := {decide := true}) [scheduleLoad, scheduleSource, scheduleSlot, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.reg_put, BitVec.add_comm (s.reg 2#5), BitVec.add_comm (s.reg 18#5), BitVec.add_assoc]

@[local simp] private theorem advance_regs (s : CPU) (n : Nat) : (s.advance n).regs = s.regs := rfl
@[local simp] private theorem write_regs (s : CPU) (m : Crypto.RISCV64.Memory) : (s.write m).regs = s.regs := rfl

private theorem stage_schedule_copy_effect (s : CPU) :
    let out := runDecoded scheduleCopy s
    out.regs = s.regs ∧ out.pc = s.pc + 32#64 ∧ out.mem =
      writeWords s.mem (s.reg 10#5) (fun i => s.reg (if i % 2 = 0 then 6#5 else 7#5)) 8 := by
  simp (config := {decide := true}) [scheduleCopy, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    List.range_succ, writeWords, BitVec.add_assoc]

def scheduleStaged (s : CPU) : CPU := runDecoded scheduleCopy (runDecoded scheduleLoad s)

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
theorem stage_schedule_round_effect (s : CPU) :
    let out := scheduleStaged s
    out.mem = writeWords s.mem (scheduleSlot s) (scheduleLanes s) 8 ∧
    out.reg 10#5 = scheduleSlot s ∧ out.pc = s.pc + 52#64 ∧
    (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 10#5 → out.reg r = s.reg r) := by
  let loaded := runDecoded scheduleLoad s
  let out := scheduleStaged s
  obtain ⟨lo, hi, addr, mem, pc, regs⟩ := stage_schedule_load_effect s
  obtain ⟨kept, position, stored⟩ := stage_schedule_copy_effect loaded
  have same (r : Reg) : out.reg r = loaded.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show out.regs = loaded.regs from kept]
  refine ⟨?_, (same _).trans addr, ?_, fun r a b c d => (same r).trans (regs r a b c d)⟩
  · change out.mem = _
    rw [show out.mem = _ from stored, show loaded.mem = _ from mem, show loaded.reg 10#5 = _ from addr]
    congr 1
    funext i
    unfold scheduleLanes
    by_cases low : i % 2 = 0
    · simpa only [if_pos low, low, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using lo
    · have high : i % 2 = 1 := by omega
      simpa only [if_neg low, high, Nat.mul_one] using hi
  · change out.pc = _
    rw [show out.pc = _ from position, show loaded.pc = _ from pc, BitVec.add_assoc]
    rfl

theorem schedule_slot_index (s : CPU) (n : Fin 11) (index : s.reg 19#5 = BitVec.ofNat 64 n.val) :
    scheduleSlot s = s.reg 18#5 + BitVec.ofNat 64 (64 * n.val) ∧
      scheduleSource s = s.reg 2#5 + BitVec.ofNat 64 (16 * n.val) := by
  have shifts : BitVec.ofNat 64 n.val <<< 6 = BitVec.ofNat 64 (64 * n.val) ∧
      BitVec.ofNat 64 n.val <<< 4 = BitVec.ofNat 64 (16 * n.val) := by
    fin_cases n <;> decide +kernel
  simp only [scheduleSlot, scheduleSource, index, shifts.1, shifts.2, and_self]

end Crypto.AES128CTR.RISCV64
