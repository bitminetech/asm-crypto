import Proofs.AES128CTR.RISCV64BitsliceIO

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

def beforeTranspose (s : CPU) : CPU :=
  let branched := beforeBitslice.step s
  if s.reg 11#5 = 0#64 then branched else runDecoded byteTransposeCode branched

def afterTranspose (s : CPU) : CPU :=
  let branched := afterBitslice.step s
  if s.reg 11#5 = 0#64 then runDecoded byteTransposeCode branched else branched

private theorem before_transpose_effect (s : CPU) (masks : TransposeMasks s) :
    let out := beforeTranspose s
    transposeWords out = (if s.reg 11#5 = 0#64 then transposeWords s else transposeBytes (transposeWords s)) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 250#64 := by
  unfold beforeTranspose
  rw [before_bitslice_effect]
  dsimp only
  by_cases forward : s.reg 11#5 = 0#64
  · simp only [if_pos forward]
    exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩
  · simp only [if_neg forward]
    have ready : TransposeMasks (s.advance 2) := masks.transport (fun _ _ => rfl)
    obtain ⟨words, regs, mem, pc⟩ := byte_transpose_effect (s.advance 2) ready
    refine ⟨words, regs, mem, ?_⟩
    rw [pc]
    change s.pc + 2#64 + 248#64 = _
    rw [BitVec.add_assoc]
    rfl

private theorem after_transpose_effect (s : CPU) (masks : TransposeMasks s) :
    let out := afterTranspose s
    transposeWords out = (if s.reg 11#5 = 0#64 then transposeBytes (transposeWords s) else transposeWords s) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 250#64 := by
  unfold afterTranspose
  rw [after_bitslice_effect]
  dsimp only
  by_cases forward : s.reg 11#5 = 0#64
  · simp only [if_pos forward]
    have ready : TransposeMasks (s.advance 2) := masks.transport (fun _ _ => rfl)
    obtain ⟨words, regs, mem, pc⟩ := byte_transpose_effect (s.advance 2) ready
    refine ⟨words, regs, mem, ?_⟩
    rw [pc]
    change s.pc + 2#64 + 248#64 = _
    rw [BitVec.add_assoc]
    rfl
  · simp only [if_neg forward]
    exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩

def transformBitslice (s : CPU) : CPU := afterTranspose (runDecoded bitTransposeCode (beforeTranspose s))

theorem transform_bitslice_effect (s : CPU) (masks : TransposeMasks s) :
    let out := transformBitslice s
    transposeWords out = (if s.reg 11#5 = 0#64 then bitslice (transposeWords s) else unbitslice (transposeWords s)) ∧
    (∀ r, OutsideTransposeRegisters r → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 980#64 := by
  let before := beforeTranspose s
  let bits := runDecoded bitTransposeCode before
  obtain ⟨words, regs, mem, firstPC⟩ := before_transpose_effect s masks
  obtain ⟨value, kept, bitMem, bitPC⟩ := bit_transpose_effect before (masks.transport regs)
  obtain ⟨last, frame, outMem, outPC⟩ := after_transpose_effect bits ((masks.transport regs).transport kept)
  have outside : OutsideTransposeRegisters 11#5 := by unfold OutsideTransposeRegisters; decide +kernel
  have mode : bits.reg 11#5 = s.reg 11#5 := (kept _ outside).trans (regs _ outside)
  refine ⟨?_, fun r grant => (frame r grant).trans ((kept r grant).trans (regs r grant)), outMem.trans (bitMem.trans mem), ?_⟩
  · change transposeWords (afterTranspose bits) = _
    rw [last, mode, value, words]
    split <;> rfl
  · change (afterTranspose bits).pc = _
    rw [outPC, bitPC, firstPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl

def executeBitsliceCore (s : CPU) : CPU :=
  runDecoded storeLanes (transformBitslice (runDecoded loadLanes (runDecoded maskSetupCode s)))

theorem bitslice_core_effect (s : CPU) :
    let decoded := fun i : Fin 8 => s.mem.read64 (laneAddress s i)
    let packed := if s.reg 11#5 = 0#64 then bitslice decoded else unbitslice decoded
    let out := executeBitsliceCore s
    out.mem = writeLanes s.mem (s.reg 10#5) packed (List.finRange 8) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 1#5 = s.reg 1#5 ∧ out.pc = s.pc + 1122#64 := by
  let initial := runDecoded maskSetupCode s
  let loaded := runDecoded loadLanes initial
  let packed := transformBitslice loaded
  obtain ⟨mem0, pc0, arg0, mode0, sp0, lr0⟩ := mask_setup_frame s
  obtain ⟨words, regs, mem, pc⟩ := load_lanes_effect initial
  have masks : TransposeMasks loaded := (mask_setup_values s).transport (fun r outside => regs r outside.2)
  obtain ⟨value, kept, data, cursor⟩ := transform_bitslice_effect loaded masks
  obtain ⟨memory, stored, next⟩ := store_lanes_effect packed
  have r10 : OutsideTransposeRegisters 10#5 := by unfold OutsideTransposeRegisters; decide +kernel
  have r11 : OutsideTransposeRegisters 11#5 := by unfold OutsideTransposeRegisters; decide +kernel
  have r1 : OutsideTransposeRegisters 1#5 := by unfold OutsideTransposeRegisters; decide +kernel
  have r2 : OutsideTransposeRegisters 2#5 := by unfold OutsideTransposeRegisters; decide +kernel
  have pointer : packed.reg 10#5 = s.reg 10#5 := (kept _ r10).trans ((regs _ r10.2).trans arg0)
  have mode : loaded.reg 11#5 = s.reg 11#5 := (regs _ r11.2).trans mode0
  have input : (fun i : Fin 8 => initial.mem.read64 (laneAddress initial i)) = fun i : Fin 8 => s.mem.read64 (laneAddress s i) := by
    funext i
    rw [mem0, laneAddress, laneAddress, arg0]
  dsimp only
  unfold executeBitsliceCore
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memory, data, mem, mem0, pointer, value, mode, words, input]
  · change (runDecoded storeLanes packed).reg 2#5 = _
    unfold CPU.reg
    rw [stored]
    exact (kept _ r2).trans ((regs _ r2.2).trans sp0)
  · change (runDecoded storeLanes packed).reg 1#5 = _
    unfold CPU.reg
    rw [stored]
    exact (kept _ r1).trans ((regs _ r1.2).trans lr0)
  · rw [next, cursor, pc, pc0]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.AES128CTR.RISCV64
