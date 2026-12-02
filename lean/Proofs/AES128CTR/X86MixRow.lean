import Proofs.AES128CTR.X86MixMemory

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def mixPC (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 (mixOffset + offset)

def mixRowInputs (s : Cpu) : Cpu := execute shiftRowsCode (step (mixReadIndexed .r8 .rdi) s)
def mixRowGate (s : Cpu) : Cpu := execute (mixColumnGate 0x47#64) (mixRowInputs s)

def mixRowStage (s : Cpu) : Cpu :=
  let ready := mixRowGate s
  if s.regs.get .rdx = 0#64 then ready
  else step (mixWriteIndexed .rsp .r10) (rotateColumns ready)

def runMixRow (s : Cpu) : Cpu := step (mixWriteIndexed .rdi .r9) (mixRowStage s)

def rowPlane (s : Cpu) : Val := shiftRowsPlane (s.mem.readSize .q (mixIndexedAddress s .rdi))
def rowDifference (s : Cpu) : Val := rowPlane s ^^^ rotateOne (rowPlane s)
def rowPartial (s : Cpu) : Val := rotateOne (rowPlane s) ^^^ rotateTwo (rowDifference s)

def mixRowMemory (s : Cpu) : Mem :=
  let finalRound := s.regs.get .rdx = 0#64
  let scratch := if finalRound then s.mem else s.mem.writeSize .q (mixIndexedAddress s .rsp) (rowPartial s)
  scratch.writeSize .q (mixIndexedAddress s .rdi) (if finalRound then rowPlane s else rowDifference s)

def keepRowRegister (r : GPR) : Prop := r ≠ .rax ∧ r ≠ .r8 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11

instance (r : GPR) : Decidable (keepRowRegister r) := by
  unfold keepRowRegister
  infer_instance

theorem mix_pc_add (base : Val) (offset span : Nat) :
    mixPC base offset + BitVec.ofNat 64 span = mixPC base (offset + span) := by
  simp only [mixPC, BitVec.ofNat_add, BitVec.add_assoc]

theorem mix_row_inputs_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = mixPC base 6) (literals : ShiftRowsLiterals base s.mem) :
    let out := mixRowInputs s
    out.regs.get .r9 = rowPlane s ∧ (∀ r, keepRowRegister r → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = mixPC base 0x7a := by
  let loaded := step (mixReadIndexed .r8 .rdi) s
  have load := mix_read_indexed_effect s .r8 .rdi live
  have mem : loaded.mem = s.mem := by dsimp only [loaded]; rw [load]
  have atShift : loaded.rip = mixPC base 0xa := by
    rw [show loaded.rip = s.rip + 4#64 from congrArg Cpu.rip load, pc]
    exact mix_pc_add base 6 4
  have loading : loaded.ms = none := by dsimp only [loaded]; rwa [load]
  have masks : ShiftRowsLiterals base loaded.mem := by rw [mem]; exact literals
  rw [mixRowInputs]
  obtain ⟨plane, frame, afterShift⟩ := shift_rows_effect loaded base loading atShift masks
  refine ⟨?_, ?_, frame.mem.trans mem, frame.active, afterShift⟩
  · unfold rowPlane
    have input : loaded.regs.get .r8 = s.mem.readSize .q (mixIndexedAddress s .rdi) := by
      dsimp only [loaded]
      rw [load]
      change (s.regs.set .r8 (s.mem.readSize .q (mixIndexedAddress s .rdi))).get .r8 = _
      exact Regs.get_set_same _ _ _
    rw [plane, input]
  · intro r kept
    have unchanged : loaded.regs.get r = s.regs.get r := by
      dsimp only [loaded]
      rw [load]
      change (s.regs.set .r8 (s.mem.readSize .q (mixIndexedAddress s .rdi))).get r = _
      exact Regs.get_set_ne _ _ _ _ kept.2.1.symm
    exact (frame.regs r kept.1 kept.2.2.1).trans unchanged

theorem mix_row_gate_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = mixPC base 6) (literals : ShiftRowsLiterals base s.mem)
    (skip : canonical (mixPC base 0xc6) = true) :
    let out := mixRowGate s
    out.regs.get .r9 = rowPlane s ∧ (∀ r, keepRowRegister r → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = mixPC base (if s.regs.get .rdx = 0#64 then 0xc6 else 0x7f) := by
  let rows := mixRowInputs s
  obtain ⟨plane, regs, mem, ready, cursor⟩ := mix_row_inputs_effect s base live pc literals
  have target : canonical (rows.rip + (5#64 + 0x47#64)) = true := by
    rw [cursor, show 5#64 + 0x47#64 = BitVec.ofNat 64 0x4c from rfl, mix_pc_add]
    exact skip
  rw [mixRowGate]
  obtain ⟨gate, same, contents, active⟩ := mix_column_gate_effect rows 0x47#64 ready target
  refine ⟨(congrArg (·.get .r9) same).trans plane,
    fun r keep => (congrArg (·.get r) same).trans (regs r keep), contents.trans mem, active, ?_⟩
  rw [gate, cursor, regs .rdx (by decide)]
  by_cases finalRound : s.regs.get .rdx = 0#64
  · rw [if_pos finalRound, if_pos finalRound]
    exact mix_pc_add base 0x7a 0x4c
  · rw [if_neg finalRound, if_neg finalRound]
    exact mix_pc_add base 0x7a 5

private theorem row_address_eq {s t : Cpu} (r : GPR)
    (base : t.regs.get r = s.regs.get r) (index : t.regs.get .rcx = s.regs.get .rcx) :
    mixIndexedAddress t r = mixIndexedAddress s r := by simp only [mixIndexedAddress, base, index]

set_option maxRecDepth 8192 in
theorem mix_row_effect (s : Cpu) (base : Val) (live : s.ms = none) (pc : s.rip = mixPC base 6)
    (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (skip : canonical (mixPC base 0xc6) = true) :
    let out := runMixRow s
    out.mem = mixRowMemory s ∧ (∀ r, keepRowRegister r → out.regs.get r = s.regs.get r) ∧
    out.ms = none ∧ out.rip = mixPC base 0xca := by
  let gate := mixRowGate s
  obtain ⟨value, gateRegs, gateMem, active, cursor⟩ := mix_row_gate_effect s base live pc rows skip
  have stage : let out := mixRowStage s
      out.mem = (if s.regs.get .rdx = 0#64 then s.mem else s.mem.writeSize .q (mixIndexedAddress s .rsp) (rowPartial s)) ∧
      out.regs.get .r9 = (if s.regs.get .rdx = 0#64 then rowPlane s else rowDifference s) ∧
      (∀ r, keepRowRegister r → out.regs.get r = s.regs.get r) ∧ out.ms = none ∧ out.rip = mixPC base 0xc6 := by
    dsimp only
    rw [mixRowStage]
    by_cases finalRound : s.regs.get .rdx = 0#64
    · simp only [if_pos finalRound]
      exact ⟨gateMem, value, gateRegs, active, by simpa only [if_pos finalRound] using cursor⟩
    · simp only [if_neg finalRound]
      let rotated := rotateColumns gate
      have atRotate : gate.rip = mixPC base 0x7f := by simpa only [if_neg finalRound] using cursor
      have literals : RotationLiterals base gate.mem := by rw [gateMem]; exact rotations
      obtain ⟨difference, combined, frame, nextPC⟩ := mix_rotate_effect gate base active atRotate literals
      have regs (r : GPR) (keep : keepRowRegister r) : rotated.regs.get r = s.regs.get r :=
        (frame.regs r keep.1 keep.2.2.1 keep.2.2.2.1 keep.2.2.2.2).trans (gateRegs r keep)
      have addr := row_address_eq .rsp (regs .rsp (by decide)) (regs .rcx (by decide))
      rw [mix_write_indexed_effect rotated .rsp .r10 frame.active]
      refine ⟨?_, ?_, regs, frame.active, ?_⟩
      · change (rotated.mem.writeSize .q (mixIndexedAddress rotated .rsp) (rotated.regs.get .r10)) = _
        rw [addr, frame.memory, gateMem, combined, value]
        rfl
      · change rotated.regs.get .r9 = _
        rw [difference, value]
        rfl
      · change rotated.rip + 4#64 = _
        rw [nextPC]
        exact mix_pc_add base 0xc2 4
  obtain ⟨scratch, plane, regs, running, beginStore⟩ := stage
  rw [runMixRow, mix_write_indexed_effect _ .rdi .r9 running]
  refine ⟨?_, regs, running, ?_⟩
  · change (mixRowStage s).mem.writeSize .q (mixIndexedAddress (mixRowStage s) .rdi) ((mixRowStage s).regs.get .r9) = _
    rw [scratch, plane, row_address_eq .rdi (regs .rdi (by decide)) (regs .rcx (by decide))]
    rfl
  · change (mixRowStage s).rip + 4#64 = _
    rw [beginStore]
    exact mix_pc_add base 0xc6 4

end Crypto.AES128CTR.X86_64
