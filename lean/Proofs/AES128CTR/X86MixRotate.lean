import Proofs.AES128CTR.X86ShiftRows

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

private def maskOperand (disp : Val) : Operand := .mem {ripRel := true, disp := disp}
private def mask (r : GPR) (disp : Val) : Instr := ⟨.bin .and .q (.reg r) (maskOperand disp), 7⟩
private def combine (op : BinKind) (dst src : GPR) : Instr := ⟨.bin op .q (.reg dst) (.reg src), 3⟩

def rotateOneCode : List Instr :=
  [move .r10 .r9, ⟨.shift .shr .q (.reg .r10) (.imm8 1#8), 3⟩, mask .r10 0x231#64,
    move .rax .r9, ⟨.shift .shl .q (.reg .rax) (.imm8 3#8), 4⟩, mask .rax 0x22b#64,
    combine .or .r10 .rax, combine .xor .r9 .r10]

def rotateTwoCode : List Instr :=
  [move .r11 .r9, ⟨.shift .shr .q (.reg .r11) (.imm8 2#8), 4⟩, mask .r11 0x21f#64,
    move .rax .r9, ⟨.shift .shl .q (.reg .rax) (.imm8 2#8), 4⟩, mask .rax 0x219#64,
    combine .or .r11 .rax, combine .xor .r10 .r11]

theorem mix_rotations_bound :
    (((mixInstructions.drop 1).drop 31).take 8).mapM decodeChunk = some rotateOneCode ∧
    (((mixInstructions.drop 1).drop 39).take 8).mapM decodeChunk = some rotateTwoCode := by
  decide +kernel

structure RotationLiterals (base : Val) (m : Mem) : Prop where
  oneLow : m.readSize .q (base + BitVec.ofNat 64 (literalsOffset + 104)) = 0x7777777777777777#64
  oneHigh : m.readSize .q (base + BitVec.ofNat 64 (literalsOffset + 112)) = 0x8888888888888888#64
  twoLow : m.readSize .q (base + BitVec.ofNat 64 (literalsOffset + 120)) = 0x3333333333333333#64
  twoHigh : m.readSize .q (base + BitVec.ofNat 64 (literalsOffset + 128)) = 0xCCCCCCCCCCCCCCCC#64

private theorem one_literal_addresses (base pc : Val) (same : pc = base + BitVec.ofNat 64 (mixOffset + 0x82)) :
    pc + 574#64 = base + BitVec.ofNat 64 (literalsOffset + 104) ∧
    pc + 582#64 = base + BitVec.ofNat 64 (literalsOffset + 112) := by
  rw [same, BitVec.add_assoc, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

private theorem two_literal_addresses (base pc : Val) (same : pc = base + BitVec.ofNat 64 (mixOffset + 0xa3)) :
    pc + 557#64 = base + BitVec.ofNat 64 (literalsOffset + 120) ∧
    pc + 565#64 = base + BitVec.ofNat 64 (literalsOffset + 128) := by
  rw [same, BitVec.add_assoc, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

structure MixRotateFrame (s out : Cpu) : Prop where
  regs : ∀ r, r ≠ .rax → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → out.regs.get r = s.regs.get r
  memory : out.mem = s.mem
  active : out.ms = none

theorem MixRotateFrame.trans {a b c : Cpu} (ab : MixRotateFrame a b) (bc : MixRotateFrame b c) :
    MixRotateFrame a c :=
  ⟨fun r scratch one two three => (bc.regs r scratch one two three).trans (ab.regs r scratch one two three),
    bc.memory.trans ab.memory, bc.active⟩

set_option maxRecDepth 4096 in
theorem rotate_one_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0x82)) (literals : RotationLiterals base s.mem) :
    let out := execute rotateOneCode s
    out.regs.get .r10 = rotateOne (s.regs.get .r9) ∧
      out.regs.get .r9 = s.regs.get .r9 ^^^ rotateOne (s.regs.get .r9) ∧
      MixRotateFrame s out ∧ out.rip = base + BitVec.ofNat 64 (mixOffset + 0xa3) := by
  obtain ⟨low, high⟩ := one_literal_addresses base s.rip pc
  simp only [execute, rotateOneCode, List.foldl_cons, List.foldl_nil, mask, combine]
  rw [move_effect s .r10 .r9 live, step_shift_reg_nonzero .shr .q .r10 _ (by exact live) (by decide)]
  rw [step_and_reg_op .q .r10 false (maskOperand _) (by exact live) rfl]
  rw [move_effect _ .rax .r9 (by exact live), step_shift_reg_nonzero .shl .q .rax _ (by exact live) (by decide)]
  rw [step_and_reg_op .q .rax false (maskOperand _) (by exact live) rfl]
  rw [step_or_reg_reg .q .r10 .rax (by exact live), step_xor_reg_reg .q .r9 .r10 (by exact live)]
  refine ⟨?_, ?_, ⟨?_, rfl, live⟩, ?_⟩
  · simp (config := {decide := true}) [maskOperand, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
      Value.writeView_q, Value.trunc_q, Flags.shiftCount, Regs.get_set_same, Regs.get_set_ne, rotateOne,
      BitVec.add_assoc, low, high, literals.oneLow, literals.oneHigh]
  · simp (config := {decide := true}) [maskOperand, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
      Value.writeView_q, Value.trunc_q, Flags.shiftCount, Regs.get_set_same, Regs.get_set_ne, rotateOne,
      BitVec.add_assoc, low, high, literals.oneLow, literals.oneHigh]
  · intro r a b c _
    have keepA (rs : Regs) (v : Val) := Regs.get_set_ne rs .rax r v a.symm
    have keepB (rs : Regs) (v : Val) := Regs.get_set_ne rs .r9 r v b.symm
    have keepC (rs : Regs) (v : Val) := Regs.get_set_ne rs .r10 r v c.symm
    simp only [keepA, keepB, keepC]
  · simp only [pc, BitVec.add_assoc, BitVec.reduceAdd]
    rfl

set_option maxRecDepth 4096 in
theorem rotate_two_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0xa3)) (literals : RotationLiterals base s.mem) :
    let out := execute rotateTwoCode s
    out.regs.get .r10 = s.regs.get .r10 ^^^ rotateTwo (s.regs.get .r9) ∧
      out.regs.get .r9 = s.regs.get .r9 ∧ MixRotateFrame s out ∧ out.rip = s.rip + 34#64 := by
  obtain ⟨low, high⟩ := two_literal_addresses base s.rip pc
  simp only [execute, rotateTwoCode, List.foldl_cons, List.foldl_nil, mask, combine]
  rw [move_effect s .r11 .r9 live, step_shift_reg_nonzero .shr .q .r11 _ (by exact live) (by decide)]
  rw [step_and_reg_op .q .r11 false (maskOperand _) (by exact live) rfl]
  rw [move_effect _ .rax .r9 (by exact live), step_shift_reg_nonzero .shl .q .rax _ (by exact live) (by decide)]
  rw [step_and_reg_op .q .rax false (maskOperand _) (by exact live) rfl]
  rw [step_or_reg_reg .q .r11 .rax (by exact live), step_xor_reg_reg .q .r10 .r11 (by exact live)]
  refine ⟨?_, ?_, ⟨?_, rfl, live⟩, ?_⟩
  · simp (config := {decide := true}) [maskOperand, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
      Value.writeView_q, Value.trunc_q, Flags.shiftCount, Regs.get_set_same, Regs.get_set_ne, rotateTwo,
      BitVec.add_assoc, low, high, literals.twoLow, literals.twoHigh]
  · simp (config := {decide := true}) only [Regs.get_set_ne]
  · intro r a _ c d
    have keepA (rs : Regs) (v : Val) := Regs.get_set_ne rs .rax r v a.symm
    have keepC (rs : Regs) (v : Val) := Regs.get_set_ne rs .r10 r v c.symm
    have keepD (rs : Regs) (v : Val) := Regs.get_set_ne rs .r11 r v d.symm
    simp only [keepA, keepC, keepD]
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]

def rotateColumns (s : Cpu) : Cpu := execute rotateTwoCode (execute rotateOneCode s)

theorem mix_rotate_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0x82)) (literals : RotationLiterals base s.mem) :
    let t := s.regs.get .r9 ^^^ rotateOne (s.regs.get .r9)
    let out := rotateColumns s
    out.regs.get .r9 = t ∧ out.regs.get .r10 = rotateOne (s.regs.get .r9) ^^^ rotateTwo t ∧
      MixRotateFrame s out ∧ out.rip = base + BitVec.ofNat 64 (mixOffset + 0xc5) := by
  let before := execute rotateOneCode s
  obtain ⟨u, t, frame, cursor⟩ := rotate_one_effect s base live pc literals
  have masks : RotationLiterals base before.mem := by rw [frame.memory]; exact literals
  obtain ⟨value, kept, next, endPC⟩ := rotate_two_effect before base frame.active cursor masks
  refine ⟨kept.trans t, ?_, frame.trans next, ?_⟩
  · unfold rotateColumns
    rw [value, u, t]
  · unfold rotateColumns
    rw [endPC, cursor, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.X86_64
