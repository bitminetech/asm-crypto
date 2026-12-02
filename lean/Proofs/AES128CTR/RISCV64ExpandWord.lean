import Proofs.AES128CTR.RISCV64ExpandEntry
import Proofs.AES128CTR.SubWord

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def expandWordAddress (s : CPU) : BitVec 64 := s.reg 2#5 + (s.reg 19#5 <<< 2)

def expandLoadPrevious : List Op :=
  [scalar (.slli 5 19 2) 4, scalar (.add 5 5 2) 2, .loadUnsignedWord 21 5 (-4#64),
    scalar (.andi 6 19 3) 4, scalar (.branch .ne 6 0 0x4c) 4]

def expandRotateWord : List Op :=
  [scalar (.srli 6 21 8) 4, scalar (.slli 7 21 24) 4, scalar (.or 21 6 7) 4,
    scalar (.slli 21 21 32) 2, scalar (.srli 21 21 32) 4]

def expandRcon : List Op :=
  [.loadUnsignedWord 21 2 176, scalar (.load .byte 6 20 0) 4,
    scalar (.addi 20 20 1) 2, scalar (.xor 21 21 6) 4]

def expandStoreWord : List Op :=
  [scalar (.slli 5 19 2) 4, scalar (.add 5 5 2) 2, .loadUnsignedWord 6 5 (-16#64),
    scalar (.xor 21 21 6) 4, scalar (.store .word 21 5 0) 4]

def expandWordLatch : List Op :=
  [scalar (.addi 19 19 1) 2, scalar (.addi 6 0 44) 4, scalar (.branch .ltu 19 6 (-0x72#64)) 4]

set_option maxRecDepth 8192 in
theorem expand_word_code_bound :
    ((expandInstructions.drop 23).take 5).mapM decodeChunk = some expandLoadPrevious ∧
    ((expandInstructions.drop 28).take 5).mapM decodeChunk = some expandRotateWord ∧
    ((expandInstructions.drop 50).take 4).mapM decodeChunk = some expandRcon ∧
    ((expandInstructions.drop 54).take 5).mapM decodeChunk = some expandStoreWord ∧
    ((expandInstructions.drop 59).take 3).mapM decodeChunk = some expandWordLatch := by
  decide +kernel

private theorem expand_loop_mask (n : Fin 40) :
    (BitVec.ofNat 64 (n.val + 4) &&& 3#64 = 0#64) ↔ n.val % 4 = 0 := by
  fin_cases n <;> decide +kernel

private theorem load_previous_shape (s : CPU) :
    runDecoded (expandLoadPrevious.take 4) s =
      ((((s.advance 14).put 5#5 (expandWordAddress s)).put 21#5
        ((s.mem.read32 (expandWordAddress s - 4#64)).zeroExtend 64)).put 6#5 (s.reg 19#5 &&& 3#64)) := by
  simp (config := {decide := true}) [expandLoadPrevious, runDecoded, expandWordAddress, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    BitVec.add_comm (s.reg 2#5), BitVec.sub_eq_add_neg]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

theorem expand_load_previous_effect (base : BitVec 64) (s : CPU) (n : Fin 40)
    (pc : s.pc = expandPC base 0x36) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4)) :
    let out := runDecoded expandLoadPrevious s
    out.reg 21#5 = (s.mem.read32 (expandWordAddress s - 4#64)).zeroExtend 64 ∧ out.mem = s.mem ∧
    (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 21#5 → out.reg r = s.reg r) ∧
    out.pc = expandPC base (if n.val % 4 = 0 then 0x48 else 0x90) := by
  let ready := runDecoded (expandLoadPrevious.take 4) s
  have formula := load_previous_shape s
  have atBranch : ready.pc = expandPC base 0x44 := by
    rw [show ready = _ from formula, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc]
    exact expand_pc_plus base 0x36 14
  have selected : ready.reg 6#5 = 0#64 ↔ n.val % 4 = 0 := by
    rw [show ready = _ from formula]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, index, if_true, if_false]
    exact expand_loop_mask n
  have code : runDecoded expandLoadPrevious s =
      if ready.reg 6#5 = 0#64 then ready.advance 4 else {ready with pc := ready.pc + 0x4c#64} := by
    change (if !(ready.reg 6#5 == ready.reg 0#5) then {ready with pc := ready.pc + 0x4c#64} else ready.advance 4) = _
    by_cases h : ready.reg 6#5 = 0#64 <;> simp [show ready.reg 0#5 = 0#64 from rfl, h]
  have cursor : (runDecoded expandLoadPrevious s).pc = expandPC base (if n.val % 4 = 0 then 0x48 else 0x90) := by
    rw [code]
    by_cases rotate : n.val % 4 = 0
    · rw [if_pos (selected.mpr rotate), if_pos rotate, Crypto.RISCV64.pc_advance, atBranch]
      exact expand_pc_plus base 0x44 4
    · rw [if_neg (fun h => rotate (selected.mp h)), if_neg rotate]
      change ready.pc + 0x4c#64 = _
      rw [atBranch]
      exact expand_pc_plus base 0x44 0x4c
  have sameRegisters : (runDecoded expandLoadPrevious s).regs = ready.regs := by
    rw [code]
    split <;> rfl
  have read (r : Reg) : (runDecoded expandLoadPrevious s).reg r = ready.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [sameRegisters]
  have mem : (runDecoded expandLoadPrevious s).mem = s.mem := by
    rw [code]
    have unchanged : ready.mem = s.mem := by rw [show ready = _ from formula]; rfl
    split <;> exact unchanged
  refine ⟨?_, mem, ?_, cursor⟩
  · rw [read, show ready = _ from formula]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · intro r a b c
    rw [read, show ready = _ from formula]
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [Crypto.RISCV64.reg_put, zero, a, b, c]

private theorem rotate32_result (w : BitVec 32) :
    (((w.zeroExtend 64 >>> 8) ||| (w.zeroExtend 64 <<< 24)) <<< 32) >>> 32 =
      (w.rotateRight 8).zeroExtend 64 := by
  simp only [BitVec.rotateRight, BitVec.rotateRightAux]
  bv_kernel

set_option maxRecDepth 8192 in
theorem expand_rotate_word_effect (s : CPU) (w : BitVec 32) (word : s.reg 21#5 = w.zeroExtend 64) :
    let out := runDecoded expandRotateWord s
    out.reg 21#5 = (w.rotateRight 8).zeroExtend 64 ∧ out.mem = s.mem ∧ out.pc = s.pc + 18#64 ∧
    (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 21#5 → out.reg r = s.reg r) := by
  have keep (r : Reg) (a : r ≠ 6#5) (b : r ≠ 7#5) (c : r ≠ 21#5) :
      (runDecoded expandRotateWord s).reg r = s.reg r := by
    apply run_keeps_register
    simp only [expandRotateWord, List.mem_cons, List.not_mem_nil, or_false]
    intro op present
    rcases present with h | h | h | h | h <;> subst op
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => b (Option.some.inj h).symm
    all_goals exact fun h => c (Option.some.inj h).symm
  refine ⟨?_, rfl, ?_, keep⟩
  · simp (config := {decide := true}) [expandRotateWord, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
      word, rotate32_result]
  · change s.pc + 4#64 + 4#64 + 4#64 + 2#64 + 4#64 = _
    simp [BitVec.add_assoc]

theorem expand_rcon_effect (s : CPU) :
    let out := runDecoded expandRcon s
    out.reg 21#5 = ((s.mem.read32 (s.reg 2#5 + 176#64)).zeroExtend 64 ^^^
      (s.mem.read8 (s.reg 20#5)).zeroExtend 64) ∧
    out.reg 20#5 = s.reg 20#5 + 1#64 ∧ out.mem = s.mem ∧ out.pc = s.pc + 14#64 ∧
    (∀ r, r ≠ 6#5 → r ≠ 20#5 → r ≠ 21#5 → out.reg r = s.reg r) := by
  have keep (r : Reg) (a : r ≠ 6#5) (b : r ≠ 20#5) (c : r ≠ 21#5) :
      (runDecoded expandRcon s).reg r = s.reg r := by
    apply run_keeps_register
    simp only [expandRcon, List.mem_cons, List.not_mem_nil, or_false]
    intro op present
    rcases present with h | h | h | h <;> subst op
    · exact fun h => c (Option.some.inj h).symm
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => b (Option.some.inj h).symm
    · exact fun h => c (Option.some.inj h).symm
  refine ⟨?_, ?_, rfl, ?_, keep⟩
  · simp (config := {decide := true}) [expandRcon, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put]
  · simp (config := {decide := true}) [expandRcon, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  · change s.pc + 4#64 + 4#64 + 2#64 + 4#64 = _
    simp [BitVec.add_assoc]

def expandedWord (s : CPU) : BitVec 64 :=
  s.reg 21#5 ^^^ (s.mem.read32 (expandWordAddress s - 16#64)).zeroExtend 64

theorem expand_store_word_effect (s : CPU) :
    let out := runDecoded expandStoreWord s
    out.mem = s.mem.write32 (expandWordAddress s) ((expandedWord s).setWidth 32) ∧
    out.reg 21#5 = expandedWord s ∧ out.pc = s.pc + 18#64 ∧
    (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 21#5 → out.reg r = s.reg r) := by
  have keep (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 21#5) :
      (runDecoded expandStoreWord s).reg r = s.reg r := by
    apply run_keeps_register
    simp only [expandStoreWord, List.mem_cons, List.not_mem_nil, or_false]
    intro op present
    rcases present with h | h | h | h | h <;> subst op
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => a (Option.some.inj h).symm
    · exact fun h => b (Option.some.inj h).symm
    · exact fun h => c (Option.some.inj h).symm
    · intro impossible
      cases impossible
  refine ⟨?_, ?_, ?_, keep⟩
  · simp (config := {decide := true}) [expandStoreWord, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_put, expandedWord,
      expandWordAddress, BitVec.add_comm (s.reg 2#5), BitVec.sub_eq_add_neg]
  · simp (config := {decide := true}) [expandStoreWord, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, expandedWord, expandWordAddress,
      BitVec.add_comm (s.reg 2#5), BitVec.sub_eq_add_neg]
  · change s.pc + 4#64 + 2#64 + 4#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]

theorem expand_word_latch_effect (base : BitVec 64) (s : CPU) (n : Fin 40)
    (pc : s.pc = expandPC base 0xa2) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4)) :
    let out := runDecoded expandWordLatch s
    out.reg 19#5 = BitVec.ofNat 64 (n.val + 5) ∧ out.mem = s.mem ∧
    (∀ r, r ≠ 6#5 → r ≠ 19#5 → out.reg r = s.reg r) ∧
    out.pc = expandPC base (if n.val + 1 < 40 then 0x36 else 0xac) := by
  let value := BitVec.ofNat 64 (n.val + 5)
  let ready := (((s.advance 2).put 19#5 value).advance 4).put 6#5 44#64
  have update : s.reg 19#5 + 1#64 = value := by rw [index, ← BitVec.ofNat_add]
  have setup : runDecoded (expandWordLatch.take 2) s = ready := by
    simp [expandWordLatch, ready, ← update, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
  have code : runDecoded expandWordLatch s =
      if BitVec.ult (ready.reg 19#5) (ready.reg 6#5) then {ready with pc := ready.pc - 0x72#64} else ready.advance 4 := by
    change (scalar (.branch .ltu 19 6 (-0x72#64)) 4).step (runDecoded (expandWordLatch.take 2) s) = _
    rw [setup]
    simp only [scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, BitVec.sub_eq_add_neg]
    rfl
  have reg19 : ready.reg 19#5 = value := by
    simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have reg6 : ready.reg 6#5 = 44#64 := by
    simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have cmp : BitVec.ult value 44#64 = decide (n.val + 1 < 40) := by
    fin_cases n <;> decide +kernel
  have cursor : ready.pc = expandPC base 0xa8 := by
    simp only [ready, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, expand_pc_plus]
  have jump : ready.pc - 0x72#64 = expandPC base 0x36 := by
    rw [cursor, expandPC, expandPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have branch : (runDecoded expandWordLatch s).pc = expandPC base (if n.val + 1 < 40 then 0x36 else 0xac) := by
    rw [code, reg19, reg6, cmp]
    by_cases again : n.val + 1 < 40
    · simp [again, jump]
    · simp [again, cursor, expand_pc_plus]
  refine ⟨?_, ?_, ?_, branch⟩
  · rw [code]
    split <;> exact reg19
  · rw [code]
    split <;> rfl
  · intro r a b
    have kept : ready.reg r = s.reg r := by
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [ready, Crypto.RISCV64.reg_put, zero, a, b]
    rw [code]
    split <;> exact kept

end Crypto.AES128CTR.RISCV64
