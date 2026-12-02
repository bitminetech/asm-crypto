import Proofs.AES128CTR.X86ExpandCalls

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def readSubWord : Instr := ⟨.mov .d (.reg .r14) (.mem {base := some .rsp, disp := 176#64}), 8⟩
def readRoundConstant : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .r13}), 5⟩
def nextRoundConstant : Instr := ⟨.un .inc .q (.reg .r13), 3⟩
def xorRoundConstant : Instr := ⟨.bin .xor .d (.reg .r14) (.reg .rax), 3⟩
def applyRoundConstantCode : List Instr := [readSubWord, readRoundConstant, nextRoundConstant, xorRoundConstant]

theorem expand_rcon_code_bound :
    ((expandInstructions.drop 36).take 4).mapM decodeChunk = some applyRoundConstantCode := by
  decide +kernel

theorem read_subword_effect (s : Cpu) (live : s.ms = none) :
    step readSubWord s = {s with
      regs := s.regs.set .r14 (Value.trunc .d (s.mem.readSize .d (subWordBuffer s)))
      rip := s.rip + 8#64} := by
  rw [readSubWord, step_mov_reg_mem _ _ _ live rfl]
  simp [subWordBuffer, Ea.addr, Ea.offset, Value.writeView, BitVec.add_comm]

theorem read_round_constant_effect (s : Cpu) (live : s.ms = none) :
    step readRoundConstant s = {s with
      regs := s.regs.set .rax ((s.mem.read (s.regs.get .r13)).setWidth 64)
      rip := s.rip + 5#64} := by
  rw [readRoundConstant, step_movx_memsrc _ _ _ _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.readMem, Mem.readSize, Size.bytes, Mem.readN, Value.zext,
    Value.trunc, Size.mask, Value.writeView]
  congr 1
  bv_kernel

private theorem inc_round_constant_effect (s : Cpu) (live : s.ms = none) :
    step nextRoundConstant s = {s with
      regs := s.regs.set .r13 (s.regs.get .r13 + 1#64)
      flags := Flags.inc .q (s.regs.get .r13) s.flags
      rip := s.rip + 3#64} := by
  rw [nextRoundConstant, step_inc_reg _ _ live]
  simp [Flags.addResult, Cpu.getReg, Value.trunc_q, Value.writeView_q]

set_option maxRecDepth 8192 in
theorem apply_round_constant_effect (s : Cpu) (live : s.ms = none) :
    let out := execute applyRoundConstantCode s
    (out.regs.get .r14).setWidth 32 =
      (s.mem.readSize .d (subWordBuffer s)).setWidth 32 ^^^ (s.mem.read (s.regs.get .r13)).setWidth 32 ∧
    out.regs.get .r13 = s.regs.get .r13 + 1#64 ∧
    (∀ r, r ≠ .rax → r ≠ .r13 → r ≠ .r14 → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + 19#64 ∧ out.ms = none := by
  simp only [applyRoundConstantCode, execute, List.foldl_cons, List.foldl_nil]
  rw [read_subword_effect _ live, read_round_constant_effect _ (by exact live), inc_round_constant_effect _ (by exact live),
    xorRoundConstant, step_xor_reg_reg .d .r14 .rax (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, Cpu.getReg, Value.writeView,
    trunc_d_setWidth, BitVec.setWidth_setWidth_of_le, live, BitVec.add_assoc]
  intro r rax rcon result
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm result), Regs.get_set_ne _ _ _ _ (Ne.symm rcon),
    Regs.get_set_ne _ _ _ _ (Ne.symm rax), Regs.get_set_ne _ _ _ _ (Ne.symm result)]

end Crypto.AES128CTR.X86_64
