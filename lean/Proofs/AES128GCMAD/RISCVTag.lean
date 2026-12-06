import Proofs.AES128GCMAD.RISCVTagLoads

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk runDecoded run_append)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

def tagAddressOp : Op := tagScalar (.add 7#5 23#5 22#5) 4
def xorTagLow : Op := tagScalar (.xor 5#5 5#5 28#5) 4
def xorTagHigh : Op := tagScalar (.xor 6#5 6#5 28#5) 4
def joinTagWords : Op := tagScalar (.or 5#5 5#5 6#5) 4
def tagFailure : Op := tagScalar (.addi 10#5 0#5 3#64) 2
def tagBranch : Op := tagScalar (.branch .ne 5#5 0#5 34#64) 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem tag_scalar_layout :
    let program := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions
    [0x1b0, 0x1fe, 0x24c, 0x250, 0x254, 0x256].map (instructionAt program) =
      [tagAddressOp, xorTagLow, xorTagHigh, joinTagWords, tagFailure, tagBranch].map some := by
  decide +kernel

def tagDifference : List Op :=
  [tagAddressOp] ++ loadTagWord 0 ++ [xorTagLow] ++ loadTagWord 8 ++ [xorTagHigh, joinTagWords, tagFailure]

def tagAddress (s : CPU) : Addr := s.reg 23#5 + s.reg 22#5

def tagDifferenceValue (s : CPU) : Addr :=
  (s.reg 5#5 ^^^ s.mem.read64 (tagAddress s)) ||| (s.reg 6#5 ^^^ s.mem.read64 (tagAddress s + 8#64))

private theorem tag_address_step (s : CPU) :
    tagAddressOp.step s = (s.advance 4).put 7#5 (tagAddress s) := rfl

private theorem xor_low_step (s : CPU) :
    xorTagLow.step s = (s.advance 4).put 5#5 (s.reg 5#5 ^^^ s.reg 28#5) := rfl

private theorem tag_finish_step (s : CPU) :
    let out := runDecoded [xorTagHigh, joinTagWords, tagFailure] s
    out.reg 5#5 = (s.reg 5#5 ||| (s.reg 6#5 ^^^ s.reg 28#5)) ∧ out.reg 10#5 = 3#64 ∧
    out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 23#5 = s.reg 23#5 ∧ out.pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [runDecoded, xorTagHigh, joinTagWords, tagFailure, tagScalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem tag_difference_effect (s : CPU) :
    let out := runDecoded tagDifference s
    out.reg 5#5 = tagDifferenceValue s ∧ out.reg 10#5 = 3#64 ∧ out.pc = s.pc + 166#64 ∧
    out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 23#5 = s.reg 23#5 := by
  let address := tagAddressOp.step s
  let lo := runDecoded (loadTagWord 0) address
  let compared := xorTagLow.step lo
  let hi := runDecoded (loadTagWord 8) compared
  have addressEffect : address = (s.advance 4).put 7#5 (tagAddress s) := tag_address_step s
  obtain ⟨loadLo, memoryLo, regsLo, pcLo⟩ := load_tag_word_effect address 0
  change lo.reg 28#5 = _ at loadLo
  change lo.mem = _ at memoryLo
  change (∀ r, r ≠ 28#5 → r ≠ 31#5 → lo.reg r = _) at regsLo
  change lo.pc = _ at pcLo
  have xor : compared = (lo.advance 4).put 5#5 (lo.reg 5#5 ^^^ lo.reg 28#5) := xor_low_step lo
  obtain ⟨loadHi, memoryHi, regsHi, pcHi⟩ := load_tag_word_effect compared 8
  change hi.reg 28#5 = _ at loadHi
  change hi.mem = _ at memoryHi
  change (∀ r, r ≠ 28#5 → r ≠ 31#5 → hi.reg r = _) at regsHi
  change hi.pc = _ at pcHi
  obtain ⟨difference, failure, memory, stack, source, pc⟩ := tag_finish_step hi
  have keepLo (r : Crypto.RISCV64.Reg) (scratch : r ≠ 28#5) (temp : r ≠ 31#5) (addressReg : r ≠ 7#5) :
      lo.reg r = s.reg r := by
    rw [regsLo r scratch temp, addressEffect]
    by_cases zero : r = 0#5
    · rw [zero]; simp [Crypto.RISCV64.CPU.reg]
    · simp [zero, addressReg]
  have addr : compared.reg 7#5 = tagAddress s := by
    rw [xor]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rw [regsLo 7#5 (by decide) (by decide), addressEffect]
    simp (config := {decide := true})
  have comparedMemory : compared.mem = s.mem := by rw [xor, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance,
    memoryLo, addressEffect, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  have kept (r : Crypto.RISCV64.Reg) (left : r ≠ 5#5) (scratch : r ≠ 28#5) (temp : r ≠ 31#5)
      (addressReg : r ≠ 7#5) : hi.reg r = s.reg r := by
    rw [regsHi r scratch temp, xor]
    by_cases zero : r = 0#5
    · rw [zero]; simp [Crypto.RISCV64.CPU.reg]
    · simpa [zero, left] using keepLo r scratch temp addressReg
  have lowDiff : hi.reg 5#5 = s.reg 5#5 ^^^ s.mem.read64 (tagAddress s) := by
    rw [regsHi 5#5 (by decide) (by decide), xor]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put]
    rw [keepLo 5#5 (by decide) (by decide) (by decide), loadLo, addressEffect]
    simp (config := {decide := true})
  have highWord : hi.reg 28#5 = s.mem.read64 (tagAddress s + 8#64) := by
    rw [loadHi, comparedMemory, addr]
  have shape : runDecoded tagDifference s = runDecoded [xorTagHigh, joinTagWords, tagFailure] hi := by
    simp only [tagDifference, run_append]
    rfl
  dsimp only
  rw [shape]
  refine ⟨?_, failure, ?_, memory.trans (memoryHi.trans comparedMemory),
    stack.trans (kept 2#5 (by decide) (by decide) (by decide) (by decide)),
    source.trans (kept 23#5 (by decide) (by decide) (by decide) (by decide))⟩
  · rw [difference, lowDiff, kept 6#5 (by decide) (by decide) (by decide) (by decide), highWord]
    rfl
  · rw [pc, pcHi, xor, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pcLo, addressEffect]
    simp [BitVec.add_assoc]

private theorem reg_at_pc (s : CPU) (pc : Addr) (r : Crypto.RISCV64.Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

set_option maxRecDepth 5000 in
theorem tag_gate_effect (s : CPU) :
    let tested := runDecoded tagDifference s
    let out := tagBranch.step tested
    out.pc = s.pc + (if tagDifferenceValue s = 0#64 then 170#64 else 200#64) ∧
    out.reg 10#5 = 3#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 23#5 = s.reg 23#5 := by
  let tested := runDecoded tagDifference s
  obtain ⟨checked, failure, pc, memory, stack, source⟩ := tag_difference_effect s
  have branch : tagBranch.step tested =
      if tested.reg 5#5 = 0#64 then tested.advance 4 else {tested with pc := tested.pc + 34#64} := by
    have zero : tested.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero tested
    by_cases same : tested.reg 5#5 = 0#64 <;>
      simp [tagBranch, tagScalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Branch.taken, zero, same]
  change tested.reg 5#5 = _ at checked
  change tested.pc = _ at pc
  change tested.reg 10#5 = _ at failure
  change tested.mem = _ at memory
  change tested.reg 2#5 = _ at stack
  change tested.reg 23#5 = _ at source
  change let out := tagBranch.step tested
    out.pc = s.pc + (if tagDifferenceValue s = 0#64 then 170#64 else 200#64) ∧
    out.reg 10#5 = 3#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 23#5 = s.reg 23#5
  dsimp only
  rw [branch, checked]
  by_cases same : tagDifferenceValue s = 0#64
  · simp only [if_pos same, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance,
      pc, failure, memory, stack, source, BitVec.add_assoc, BitVec.reduceAdd, eq_self, and_self]
  · rw [if_neg same, if_neg same]
    let next := {tested with pc := tested.pc + 34#64}
    have nextPC : next.pc = tested.pc + 34#64 := rfl
    have nextMem : next.mem = tested.mem := rfl
    have keeps (r : Crypto.RISCV64.Reg) : next.reg r = tested.reg r := reg_at_pc tested _ r
    change next.pc = _ ∧ next.reg 10#5 = _ ∧ next.mem = _ ∧ next.reg 2#5 = _ ∧ next.reg 23#5 = _
    exact ⟨by simp [nextPC, pc, BitVec.add_assoc], (keeps _).trans failure, nextMem.trans memory,
      (keeps _).trans stack, (keeps _).trans source⟩

end Crypto.AES128GCMAD.RISCV64
