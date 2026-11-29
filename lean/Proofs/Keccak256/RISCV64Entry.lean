import Proofs.Keccak256.RISCV64RoundExecution

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)

def frameBase (cpu : CPU) : Addr := cpu.reg 2#5 + 0xfffffffffffffe50#64

def entryAllocation : List Op :=
  [.core (.scalar ⟨.addi 2#5 2#5 0xfffffffffffffe50#64, 2⟩),
   .core (.scalar ⟨.store .double 11#5 2#5 424#64, 2⟩)]

def entryRead : List Op :=
  [.core (.scalar ⟨.load .double 5#5 10#5 8#64, 4⟩),
   .core (.scalar ⟨.load .double 6#5 10#5 16#64, 4⟩),
   .core (.scalar ⟨.add 5#5 5#5 10#5, 2⟩)]

def entrySave : List Op :=
  [.core (.scalar ⟨.store .double 5#5 2#5 400#64, 2⟩),
   .core (.scalar ⟨.store .double 6#5 2#5 408#64, 2⟩),
   .core (.scalar ⟨.store .double 0#5 2#5 416#64, 2⟩),
   .core (.scalar ⟨.addi 5#5 0#5 0#64, 2⟩)]

def entryCode : List Op := entryAllocation ++ entryRead ++ entrySave

theorem entryCode_decoded :
    [0, 2, 4, 8, 0xc, 0xe, 0x10, 0x12, 0x14].map decodeAt =
      entryCode.map some := by decide +kernel

theorem allocation_effect (cpu : CPU) :
    runRoundCode entryAllocation cpu =
      ((cpu.put 2#5 (frameBase cpu)).advance 4).write
        (cpu.mem.write64 (frameBase cpu + 424#64) (cpu.reg 11#5)) := by
  simp (config := { decide := true }) [entryAllocation, runRoundCode, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, frameBase,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
    Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

theorem read_entry_effect (cpu : CPU) :
    runRoundCode entryRead cpu =
      ((((cpu.advance 10).put 5#5 (cpu.mem.read64 (cpu.reg 10#5 + 8#64))).put
        6#5 (cpu.mem.read64 (cpu.reg 10#5 + 16#64))).put
        5#5 (cpu.mem.read64 (cpu.reg 10#5 + 8#64) + cpu.reg 10#5)) := by
  simp (config := { decide := true }) [entryRead, runRoundCode, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

private theorem save_entry_effect (cpu : CPU) :
    let out := runRoundCode entrySave cpu
    out.pc = cpu.pc + 8#64 ∧ out.reg 2#5 = cpu.reg 2#5 ∧ out.reg 5#5 = 0#64 ∧
      out.mem = (((cpu.mem.write64 (cpu.reg 2#5 + 400#64) (cpu.reg 5#5)).write64
        (cpu.reg 2#5 + 408#64) (cpu.reg 6#5)).write64 (cpu.reg 2#5 + 416#64) 0#64) := by
  simp (config := { decide := true }) [entrySave, runRoundCode, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.store, BitVec.add_assoc, show cpu.reg 0#5 = 0#64 from rfl]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem entry_effect (base : Addr) (cpu : CPU) (pc : cpu.pc = base)
    (separated : ∀ n : Fin 2, ∀ i j : Fin 8,
      cpu.reg 10#5 + BitVec.ofNat 64 (8 * (n.val + 1)) + BitVec.ofNat 64 i.val ≠
        frameBase cpu + 424#64 + BitVec.ofNat 64 j.val) :
    let out := runRoundCode entryCode cpu
    let frame := frameBase cpu
    let start := cpu.reg 10#5 + cpu.mem.read64 (cpu.reg 10#5 + 8#64)
    let count := cpu.mem.read64 (cpu.reg 10#5 + 16#64)
    out.pc = base + 0x16#64 ∧
    out.reg 2#5 = frame ∧ out.reg 5#5 = 0#64 ∧
    out.mem =
      ((((cpu.mem.write64 (frame + 424#64) (cpu.reg 11#5)).write64
        (frame + 400#64) start).write64 (frame + 408#64) count).write64
        (frame + 416#64) 0#64) := by
  let first := cpu.mem.write64 (frameBase cpu + 424#64) (cpu.reg 11#5)
  have header (n : Fin 2) :
      first.read64 (cpu.reg 10#5 + BitVec.ofNat 64 (8 * (n.val + 1))) =
        cpu.mem.read64 (cpu.reg 10#5 + BitVec.ofNat 64 (8 * (n.val + 1))) :=
    readWord_write_outside _ _ _ _ (separated n)
  have offset : first.read64 (cpu.reg 10#5 + 8#64) = cpu.mem.read64 (cpu.reg 10#5 + 8#64) :=
    header 0
  have count : first.read64 (cpu.reg 10#5 + 16#64) = cpu.mem.read64 (cpu.reg 10#5 + 16#64) :=
    header 1
  let allocated := runRoundCode entryAllocation cpu
  let read := runRoundCode entryRead allocated
  have setup : allocated = ((cpu.put 2#5 (frameBase cpu)).advance 4).write first :=
    allocation_effect cpu
  have accessed : read = ((((allocated.advance 10).put 5#5 (first.read64 (cpu.reg 10#5 + 8#64))).put
      6#5 (first.read64 (cpu.reg 10#5 + 16#64))).put
      5#5 (first.read64 (cpu.reg 10#5 + 8#64) + cpu.reg 10#5)) := by
    have headerAddress : allocated.reg 10#5 = cpu.reg 10#5 := by
      rw [setup]
      simp (config := { decide := true })
    have memory : allocated.mem = first := by rw [setup]; rfl
    simpa only [headerAddress, memory] using read_entry_effect allocated
  obtain ⟨endPc, endSp, endIndex, endMemory⟩ := save_entry_effect read
  simp only [entryCode, runRoundCode_append]
  change (runRoundCode entrySave read).pc = _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, endIndex, ?_⟩
  · rw [endPc, accessed, setup]
    simp [pc, BitVec.add_assoc]
  · rw [endSp, accessed, setup]
    simp (config := { decide := true })
  · rw [endMemory, accessed, setup]
    simp (config := { decide := true }) [offset, count,
      BitVec.add_comm (cpu.mem.read64 (cpu.reg 10#5 + 8#64)) (cpu.reg 10#5)]
    rfl

def blockGuard : List Op :=
  [.core (.scalar ⟨.load .double 6#5 2#5 408#64, 2⟩),
   .core (.scalar ⟨.load .double 7#5 2#5 400#64, 2⟩),
   .core (.scalar ⟨.addi 28#5 0#5 136#64, 4⟩),
   .core (.scalar ⟨.branch .geu 6#5 28#5 90#64, 4⟩)]

theorem blockGuard_decoded :
    [0x28, 0x2a, 0x2c, 0x30].map decodeAt = blockGuard.map some := by decide +kernel

set_option maxRecDepth 8192 in
theorem blockGuard_effect (base : Addr) (cpu : CPU) (left : Nat) (bound : left < 2^64)
    (pc : cpu.pc = base + 0x28#64)
    (size : cpu.mem.read64 (cpu.reg 2#5 + 408#64) = BitVec.ofNat 64 left) :
    let out := runRoundCode blockGuard cpu
    out.pc = base + (if 136 ≤ left then 0x8a else 0x34) ∧
    out.reg 6#5 = BitVec.ofNat 64 left ∧
    out.reg 7#5 = cpu.mem.read64 (cpu.reg 2#5 + 400#64) ∧ out.reg 28#5 = 136#64 ∧
    out.reg 2#5 = cpu.reg 2#5 ∧ out.mem = cpu.mem := by
  have test : (BitVec.ofNat 64 left).ult 136#64 = decide (left < 136) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    rfl
  by_cases full : 136 ≤ left
  all_goals
    have small : (left < 136) = (!decide (136 ≤ left) = true) := by
      by_cases h : 136 ≤ left <;> simp [h] <;> omega
    simp (config := { decide := true }) [runRoundCode, blockGuard, Op.step, HMACSHA256.RISCV64.Op.step,
      Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, test, small,
      pc, size, BitVec.add_assoc, full]
  all_goals try rfl
  all_goals simp (config := { decide := true }) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance]

def tailSetup : List Op :=
  [.core (.scalar ⟨.addi 29#5 2#5 200#64, 4⟩),
   .core (.scalar ⟨.addi 5#5 0#5 0#64, 2⟩)]

theorem tailSetup_decoded :
    [0x34, 0x38].map decodeAt = tailSetup.map some := by decide +kernel

theorem tailSetup_effect (base : Addr) (cpu : CPU) (pc : cpu.pc = base + 0x34#64) :
    let out := runRoundCode tailSetup cpu
    out.pc = base + 0x3a#64 ∧ out.reg 29#5 = cpu.reg 2#5 + 200#64 ∧ out.reg 5#5 = 0#64 ∧
      out.reg 2#5 = cpu.reg 2#5 ∧ out.reg 6#5 = cpu.reg 6#5 ∧
      out.reg 7#5 = cpu.reg 7#5 ∧ out.reg 28#5 = cpu.reg 28#5 ∧ out.mem = cpu.mem := by
  simp (config := { decide := true }) [runRoundCode, tailSetup, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, pc, BitVec.add_assoc]

def tailCopySetup : Op := .core (.scalar ⟨.addi 5#5 0#5 0#64, 2⟩)

theorem tailCopySetup_decoded : decodeAt 0x48 = some tailCopySetup := by decide +kernel

def absorbSetup : Op := .core (.scalar ⟨.addi 5#5 0#5 0#64, 2⟩)

theorem absorbSetup_decoded : decodeAt 0x8a = some absorbSetup := by decide +kernel

def preparePermutation : List Op :=
  [.core (.scalar ⟨.add 7#5 7#5 28#5, 2⟩),
   .core (.scalar ⟨.store .double 7#5 2#5 400#64, 2⟩),
   .core (.scalar ⟨.load .double 6#5 2#5 408#64, 2⟩),
   .core (.sub 6#5 6#5 28#5),
   .core (.scalar ⟨.store .double 6#5 2#5 408#64, 2⟩),
   .core (.scalar ⟨.auipc 17#5 0#64, 4⟩),
   .core (.scalar ⟨.addi 17#5 17#5 0x4aa#64, 4⟩),
   .core (.scalar ⟨.addi 11#5 0#5 24#64, 2⟩)]

theorem preparePermutation_decoded :
    [0xaa, 0xac, 0xae, 0xb0, 0xb4, 0xb6, 0xba, 0xbe].map decodeAt =
      preparePermutation.map some := by decide +kernel

set_option maxRecDepth 8192 in
theorem preparePermutation_effect (base : Addr) (cpu : CPU)
    (pc : cpu.pc = base + 0xaa#64) (rate : cpu.reg 28#5 = 136#64) :
    let out := runRoundCode preparePermutation cpu
    let frame := cpu.reg 2#5
    out.pc = base + 0xc0#64 ∧ out.reg 2#5 = frame ∧
    out.reg 17#5 = base + 0x560#64 ∧ out.reg 11#5 = 24#64 ∧
    out.mem = (cpu.mem.write64 (frame + 400#64) (cpu.reg 7#5 + 136#64)).write64
      (frame + 408#64) (cpu.mem.read64 (frame + 408#64) - 136#64) := by
  have disjoint (i j : Fin 8) :
      cpu.reg 2#5 + 408#64 + BitVec.ofNat 64 i.val ≠ cpu.reg 2#5 + 400#64 + BitVec.ofNat 64 j.val :=
    wordAddress_ne_of_bounds (by decide : 51 < 2^61) (by decide : 50 < 2^61) (by decide : 51 ≠ 50) i j
  have counter := readWord_write_outside cpu.mem (cpu.reg 2#5 + 408#64)
    (cpu.reg 2#5 + 400#64) (cpu.reg 7#5 + 136#64) disjoint
  simp (config := { decide := true }) [runRoundCode, preparePermutation, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, counter,
    pc, rate, BitVec.add_assoc]

end Crypto.Keccak256.RISCV64
