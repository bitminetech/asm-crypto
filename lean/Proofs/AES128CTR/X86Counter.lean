import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.Counter
import Proofs.Poly1305.X86Emit

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.ARM64 (word_add_result)
open Crypto.Poly1305.X86_64 (step_add_operand step_adc_operand add_carry)

def counterRegisters (s : Cpu) : CounterWords := ⟨s.regs.get .r14, s.regs.get .r15⟩

def incrementOffset : CTRIncrement → Nat
  | .full => 0x54
  | .low32 => 0x5e

def incrementCode : CTRIncrement → List Instr
  | .full => [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
      ⟨.bin .adc .q (.reg .r14) (.imm 0#64), 4⟩]
  | .low32 => [⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩,
      ⟨.shift .shr .q (.reg .rdx) (.imm8 32#8), 4⟩,
      ⟨.shift .shl .q (.reg .rdx) (.imm8 32#8), 4⟩,
      ⟨.un .inc .d (.reg .r15), 3⟩,
      ⟨.bin .or .q (.reg .r15) (.reg .rdx), 3⟩]

private def fragmentMatches (decoded : Option (List (Nat × Instr))) : Nat → List Instr → Bool
  | _, [] => true
  | offset, op :: tail =>
    decide (instructionAt decoded offset = some op) && fragmentMatches decoded (offset + op.len) tail

private def ctrXorDecoded :=
  decodeSequence decodeChunk Instr.len (byteLength ctrXorInstructions) 0 ctrXorInstructions

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem increment_bound (mode : CTRIncrement) :
    fragmentMatches ctrXorDecoded (incrementOffset mode) (incrementCode mode) = true := by
  cases mode <;> decide +kernel

private theorem addOne (low : BitVec 64) :
    BitVec.ofNat 64 (addWord low 1#64 false).2.toNat = (if low + 1#64 = 0#64 then 1#64 else 0#64) := by
  change BitVec.ofNat 64 (decide (2 ^ 64 ≤ low.toNat + 1)).toNat = _
  by_cases zero : low + 1#64 = 0#64
  · rw [if_pos zero, show decide (2 ^ 64 ≤ low.toNat + 1) = true from decide_eq_true ((counterCarry low).mp zero)]
    rfl
  · have small : ¬ 2 ^ 64 ≤ low.toNat + 1 := fun large => zero ((counterCarry low).mpr large)
    rw [if_neg zero, show decide (2 ^ 64 ≤ low.toNat + 1) = false from decide_eq_false small]
    rfl

set_option maxRecDepth 4096 in
theorem increment_full_effect (s : Cpu) (live : s.ms = none) :
    let out := execute (incrementCode .full) s
    counterRegisters out = (counterRegisters s).advance .full ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 8#64 ∧
      (∀ r, r ≠ .r14 → r ≠ .r15 → r ≠ .rdx → out.regs.get r = s.regs.get r) := by
  have program : execute (incrementCode .full) s =
      step ⟨.bin .adc .q (.reg .r14) (.imm 0#64), 4⟩ (step ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩ s) := rfl
  rw [program, step_add_operand _ _ _ _ live (by decide), step_adc_operand _ _ _ _ (by simpa) (by decide)]
  have maskOne : 1#64 &&& Size.q.mask = 1#64 := by decide
  simp (config := {decide := true}) [counterRegisters, CounterWords.advance, Cpu.readOperand, word_add_result,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Regs.get_set_same,
    Regs.get_set_ne, maskOne, add_carry, BitVec.add_assoc, addOne, live]
  intro r a b _
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b)]

private def counterView (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

@[local simp] private theorem qMask (word : Val) : word &&& Size.q.mask = word := by
  change word &&& BitVec.allOnes 64 = word
  exact BitVec.and_allOnes

private theorem moveProjection (s : Cpu) (live : s.ms = none) :
    counterView (step ⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩ s) =
      (s.regs.set .rdx (s.regs.get .r15), s.rip + 3#64, s.mem, none) := by
  simp [counterView, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]

private def shift32 (left : Bool) : Instr :=
  ⟨.shift (if left then .shl else .shr) .q (.reg .rdx) (.imm8 32#8), 4⟩

private theorem shiftProjection (s : Cpu) (left : Bool) (live : s.ms = none) :
    counterView (step (shift32 left) s) =
      (s.regs.set .rdx (if left then s.regs.get .rdx <<< (32 : Nat) else s.regs.get .rdx >>> (32 : Nat)),
        s.rip + 4#64, s.mem, none) := by
  cases left <;>
    simp (config := {decide := true}) [shift32, counterView, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Flags.shiftCount, Value.writeView, Value.trunc]

private theorem incProjection (s : Cpu) (live : s.ms = none) :
    counterView (step ⟨.un .inc .d (.reg .r15), 3⟩ s) =
      (s.regs.set .r15 (((s.regs.get .r15).extractLsb' 0 32 + 1#32).zeroExtend 64),
        s.rip + 3#64, s.mem, none) := by
  simp [counterView, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Flags.addResult, Size.mask]
  apply congrArg (s.regs.set .r15)
  generalize s.regs.get .r15 = word
  rw [BitVec.and_assoc, BitVec.and_self]
  change ((word &&& 0x00000000ffffffff#64) + 1#64) &&& 0x00000000ffffffff#64 =
    ((word.extractLsb' 0 32) + 1#32).zeroExtend 64
  apply BitVec.eq_of_toNat_eq
  have mask (x : BitVec 64) : (x &&& 0x00000000ffffffff#64).toNat = x.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and]
    change x.toNat &&& (2 ^ 32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have value : (word.extractLsb' 0 32).toNat = word.toNat % 2 ^ 32 := rfl
  rw [mask, BitVec.toNat_add, mask, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, value]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have small := Nat.mod_lt word.toNat (by decide : 0 < 2 ^ 32)
  omega

private theorem orProjection (s : Cpu) (live : s.ms = none) :
    counterView (step ⟨.bin .or .q (.reg .r15) (.reg .rdx), 3⟩ s) =
      (s.regs.set .r15 (s.regs.get .r15 ||| s.regs.get .rdx), s.rip + 3#64, s.mem, none) := by
  simp [counterView, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, Cpu.undefBit]

private theorem splitView {s : Cpu} {registers : Regs} {pc : Val} {memory : Mem}
    (h : counterView s = (registers, pc, memory, none)) :
    s.regs = registers ∧ s.rip = pc ∧ s.mem = memory ∧ s.ms = none := by
  simpa only [counterView, Prod.mk.injEq] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem increment_low32_effect (s : Cpu) (live : s.ms = none) :
    let out := execute (incrementCode .low32) s
    counterRegisters out = (counterRegisters s).advance .low32 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 17#64 ∧
      (∀ r, r ≠ .r14 → r ≠ .r15 → r ≠ .rdx → out.regs.get r = s.regs.get r) := by
  let a := step ⟨.mov .q (.reg .rdx) (.reg .r15), 3⟩ s
  obtain ⟨regA, pcA, memA, liveA⟩ := splitView (moveProjection s live)
  let b := step (shift32 false) a
  obtain ⟨regB, pcB, memB, liveB⟩ := splitView (shiftProjection a false liveA)
  let c := step (shift32 true) b
  obtain ⟨regC, pcC, memC, liveC⟩ := splitView (shiftProjection b true liveB)
  let d := step ⟨.un .inc .d (.reg .r15), 3⟩ c
  obtain ⟨regD, pcD, memD, liveD⟩ := splitView (incProjection c liveC)
  let out := step ⟨.bin .or .q (.reg .r15) (.reg .rdx), 3⟩ d
  obtain ⟨regOut, pcOut, memOut, liveOut⟩ := splitView (orProjection d liveD)
  change counterRegisters out = (counterRegisters s).advance .low32 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 17#64 ∧
      (∀ r, r ≠ .r14 → r ≠ .r15 → r ≠ .rdx → out.regs.get r = s.regs.get r)
  refine ⟨?_, memOut.trans (memD.trans (memC.trans (memB.trans memA))), liveOut, ?_, ?_⟩
  · unfold counterRegisters CounterWords.advance
    change out.regs = _ at regOut
    change d.regs = _ at regD
    change c.regs = _ at regC
    change b.regs = _ at regB
    change a.regs = _ at regA
    rw [regOut, regD, regC, regB, regA]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
    generalize s.regs.get .r15 = low
    rw [BitVec.or_comm]
    exact counterJoin low (low.extractLsb' 0 32 + 1#32)
  · change out.rip = _ at pcOut
    change d.rip = _ at pcD
    change c.rip = _ at pcC
    change b.rip = _ at pcB
    change a.rip = _ at pcA
    rw [pcOut, pcD, pcC, pcB, pcA]
    simp [BitVec.add_assoc]
  · intro r _ low scratch
    have first : a.regs = _ := regA
    have second : b.regs = _ := regB
    have third : c.regs = _ := regC
    have fourth : d.regs = _ := regD
    have last : out.regs = _ := regOut
    rw [last, Regs.get_set_ne _ _ _ _ low.symm, fourth, Regs.get_set_ne _ _ _ _ low.symm,
      third, Regs.get_set_ne _ _ _ _ scratch.symm, second, Regs.get_set_ne _ _ _ _ scratch.symm,
      first, Regs.get_set_ne _ _ _ _ scratch.symm]

end Crypto.AES128CTR.X86_64
