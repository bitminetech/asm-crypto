import Proofs.ChaCha20.RISCV64Round
import Proofs.ChaCha20.Stream

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open EthLib.Cryptography.ChaCha20Poly1305 (State doubleRound)

def roundInstructions : List Instruction := doubleCode.flatMap rvInstructions

def byteCount (code : List Instruction) : Nat := (code.map Instruction.bytes).sum

def protectedRegister (reg : Reg) : Prop :=
  reg ≠ 5#5 ∧ ∀ i : Slot, reg ≠ slotReg i

private theorem operation_frame (cpu : CPU) (op : WordInstruction) (r : Reg) (keep : protectedRegister r) :
    let out := Crypto.RISCV64.run (rvInstructions op) cpu
    out.mem = cpu.mem ∧ out.reg r = cpu.reg r ∧
      out.pc = cpu.pc + BitVec.ofNat 64 (byteCount (rvInstructions op)) := by
  rcases keep with ⟨temp, work⟩
  by_cases zero : r = 0#5
  · subst r
    cases op <;> simp [rvInstructions, Crypto.RISCV64.run, Instruction.step, byteCount,
      Crypto.RISCV64.CPU.reg, BitVec.add_assoc]
  · cases op <;> simp [rvInstructions, Crypto.RISCV64.run, Instruction.step, byteCount, temp, work,
      zero, BitVec.add_assoc]

theorem round_frame (cpu : CPU) (r : Reg) (keep : protectedRegister r) :
    let out := Crypto.RISCV64.run roundInstructions cpu
    out.mem = cpu.mem ∧ out.reg r = cpu.reg r ∧ out.pc = cpu.pc + 628#64 := by
  have generic (ops : List WordInstruction) (s : CPU) :
      let out := Crypto.RISCV64.run (ops.flatMap rvInstructions) s
      out.mem = s.mem ∧ out.reg r = s.reg r ∧
        out.pc = s.pc + BitVec.ofNat 64 (byteCount (ops.flatMap rvInstructions)) := by
    induction ops generalizing s with
    | nil => simp [Crypto.RISCV64.run, byteCount]
    | cons op rest ih =>
      let next := Crypto.RISCV64.run (rvInstructions op) s
      have nextFrame := operation_frame s op r keep
      have restFrame := ih next
      simp only [List.flatMap_cons, Crypto.RISCV64.run, List.foldl_append,
        byteCount, List.map_append, List.sum_append, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact ⟨restFrame.1.trans nextFrame.1, restFrame.2.1.trans nextFrame.2.1,
        restFrame.2.2.trans (by rw [nextFrame.2.2]; rfl)⟩
  have count : BitVec.ofNat 64 (byteCount roundInstructions) = 628#64 := by decide +kernel
  rw [← count]
  exact generic doubleCode cpu

def decrement : Instruction := ⟨.addi 6#5 6#5 (-1#64), 2⟩

def branchBack : Instruction := ⟨.branch .ne 6#5 0#5 (-630#64), 4⟩

def controlCode : List Instruction := [decrement, branchBack]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem control_decoded :
    (blockCode.map fun code => (code.filter fun (off, _) => loopControl ≤ off && off < 0x2e2).map Prod.snd) =
      some (controlCode.map fun i => .core (.scalar i)) := by decide +kernel

private theorem timer_not_slot : ∀ i : Slot, (6#5 : Reg) ≠ slotReg i := by decide +kernel

private theorem dec_result (n : Nat) :
    BitVec.ofNat 64 (n + 1) + (-1#64) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp

private theorem reg_control (cpu : CPU) (r : Reg) (value : Addr) (keep : r ≠ 6#5) :
    (cpu.put 6#5 value).reg r = cpu.reg r := by
  by_cases zero : r = 0#5
  · subst r
    simp [Crypto.RISCV64.CPU.reg]
  · rw [Crypto.RISCV64.reg_put]
    change (if r = 0#5 then 0#64 else if r = 6#5 then value else cpu.reg r) = _
    rw [if_neg zero, if_neg keep]

private theorem words_control (cpu : CPU) (v : Addr) : readWords (cpu.put 6#5 v) = readWords cpu := by
  apply Vector.ext
  intro i hi
  simp only [readWords, Vector.getElem_ofFn]
  rw [reg_control _ _ _ (timer_not_slot ⟨i, hi⟩).symm]

theorem control_effect (cpu : CPU) (n : Nat) (bounded : n < 10)
    (counter : cpu.reg 6#5 = BitVec.ofNat 64 (n + 1)) :
    let out := Crypto.RISCV64.run controlCode cpu
    out.pc = cpu.pc + (if n = 0 then 6#64 else -628#64) ∧
      out.reg 6#5 = BitVec.ofNat 64 n ∧ readWords out = readWords cpu ∧
      out.mem = cpu.mem ∧ ∀ r, r ≠ 6#5 → out.reg r = cpu.reg r := by
  let value := BitVec.ofNat 64 n
  have after := dec_result n
  have fits : n < 2 ^ 64 := by omega
  have noneLeft : (value == 0#64) = decide (n = 0) := by
    by_cases z : n = 0
    · simp [value, z]
    · have nonzero : value ≠ 0#64 := by
        intro bad
        have eq := congrArg BitVec.toNat bad
        change (BitVec.ofNat 64 n).toNat = 0 at eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at eq
        exact z eq
      simp [z, nonzero]
  let mid := (cpu.advance 2).put 6#5 value
  have dec : decrement.step cpu = mid := by
    change (cpu.advance 2).put 6#5 (cpu.reg 6#5 + -1#64) = (cpu.advance 2).put 6#5 value
    rw [counter, after]
  have branchReg : mid.reg 6#5 = value := by simp (config := { decide := true }) [mid]
  have branchZero : mid.reg 0#5 = 0#64 := by simp [Crypto.RISCV64.CPU.reg]
  have result : Crypto.RISCV64.run controlCode cpu =
      {(cpu.put 6#5 value) with pc := cpu.pc + (if n = 0 then 6#64 else -628#64)} := by
    simp only [controlCode, Crypto.RISCV64.run, List.foldl_cons, List.foldl_nil, dec]
    simp only [branchBack, Instruction.step, Crypto.RISCV64.Branch.taken, branchReg, branchZero,
      bne, noneLeft]
    by_cases empty : n = 0 <;>
      simp [empty, mid, CPU.advance, CPU.put, BitVec.add_assoc]
  rw [result]
  have readAfter : readWords {(cpu.put 6#5 value) with pc := cpu.pc + (if n = 0 then 6#64 else -628#64)} =
      readWords (cpu.put 6#5 value) := by cases cpu; rfl
  refine ⟨rfl, ?_, readAfter.trans (words_control _ _), rfl, ?_⟩
  · change (cpu.put 6#5 value).reg 6#5 = value
    simp (config := { decide := true })
  · intro r hr
    exact reg_control _ _ _ hr

def turn (cpu : CPU) : CPU := Crypto.RISCV64.run controlCode (Crypto.RISCV64.run roundInstructions cpu)

def runLoop : Nat → CPU → CPU
  | 0, cpu => cpu
  | n + 1, cpu => runLoop n (turn cpu)

private theorem keepTimer : protectedRegister 6#5 := by unfold protectedRegister; decide +kernel

set_option maxHeartbeats 5000000 in
theorem loop_effect (n : Nat) (bounded : n ≤ 10) (cpu : CPU)
    (timer : cpu.reg 6#5 = BitVec.ofNat 64 n) :
    let out := runLoop n cpu
    readWords out = rounds n (readWords cpu) ∧
    out.pc = cpu.pc + (if n = 0 then 0#64 else 634#64) ∧
    out.reg 6#5 = 0#64 ∧ out.mem = cpu.mem ∧
    ∀ r, protectedRegister r → r ≠ 6#5 → out.reg r = cpu.reg r := by
  induction n generalizing cpu with
  | zero => simp [runLoop, rounds, timer]
  | succ n ih =>
    let body := Crypto.RISCV64.run roundInstructions cpu
    let next := turn cpu
    have shape := round_frame cpu 6#5 keepTimer
    have atBody : body.reg 6#5 = BitVec.ofNat 64 (n + 1) := shape.2.1.trans timer
    have step := control_effect body n (by omega) atBody
    change next.pc = _ ∧ next.reg 6#5 = _ ∧ readWords next = readWords body ∧
      next.mem = body.mem ∧ _ at step
    change body.mem = _ ∧ body.reg 6#5 = _ ∧ body.pc = _ at shape
    have more := ih (by omega) next step.2.1
    refine ⟨?_, ?_, more.2.2.1, (more.2.2.2.1.trans step.2.2.2.1).trans shape.1, ?_⟩
    · change readWords (runLoop n next) = _
      rw [more.1, step.2.2.1, rounds]
      exact congrArg (rounds n) (round_computes cpu)
    · change (runLoop n next).pc = _
      rw [more.2.1, step.1, shape.2.2]
      by_cases empty : n = 0 <;> simp [empty, BitVec.add_assoc]
    · intro r keep notTimer
      exact ((more.2.2.2.2 r keep notTimer).trans (step.2.2.2.2 r notTimer)).trans
        (round_frame cpu r keep).2.1

end Crypto.ChaCha20.RISCV64
