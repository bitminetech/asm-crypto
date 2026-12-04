import Proofs.X25519.X86Frame
import Proofs.X25519.DecodeWords
import Proofs.Poly1305.X86AeadCode
import Proofs.Poly1305.X86MacFragments

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord step_mov)
open Crypto.Ed25519.Freeze.X86_64 (btr63)

def saveDestination : Instr := ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩

def clampLow : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8#64)), 4⟩
def setHigh : Instr := ⟨.bit .bts .q (.reg .rax) (.imm 62), 5⟩

def loadScalar : List Instr :=
  [saveDestination, loadWord .rax .rdi 0 3, clampLow, saveWord .rsp 0 .rax 4,
   loadWord .rax .rdi 8 4, saveWord .rsp 8 .rax 5,
   loadWord .rax .rdi 16 4, saveWord .rsp 16 .rax 5,
   loadWord .rax .rdi 24 4, btr63 .rax, setHigh, saveWord .rsp 24 .rax 5]

def loadCoordinate : List Instr :=
  [loadWord .rax .rsi 0 3, saveWord .rsp 32 .rax 5, saveWord .rsp 128 .rax 8,
   loadWord .rax .rsi 8 4, saveWord .rsp 40 .rax 5, saveWord .rsp 136 .rax 8,
   loadWord .rax .rsi 16 4, saveWord .rsp 48 .rax 5, saveWord .rsp 144 .rax 8,
   loadWord .rax .rsi 24 4, btr63 .rax, saveWord .rsp 56 .rax 5, saveWord .rsp 152 .rax 8]

def initOne (offset : Val) (len : Nat) : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := offset}) (.imm 1), len⟩

def initializePoints : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, initOne 160 12,
   saveWord .rsp 168 .rax 8, saveWord .rsp 176 .rax 8, saveWord .rsp 184 .rax 8,
   initOne 64 9, saveWord .rsp 72 .rax 5, saveWord .rsp 80 .rax 5, saveWord .rsp 88 .rax 5,
   saveWord .rsp 96 .rax 5, saveWord .rsp 104 .rax 5, saveWord .rsp 112 .rax 5, saveWord .rsp 120 .rax 5,
   ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩, ⟨.mov .d (.reg .r12) (.imm 254), 6⟩]

set_option maxRecDepth 16384 in
theorem initialization_bytes :
    ((instructions.drop 7).take 12).mapM decodeChunk = some loadScalar ∧
    ((instructions.drop 19).take 13).mapM decodeChunk = some loadCoordinate ∧
    ((instructions.drop 32).take 15).mapM decodeChunk = some initializePoints := by
  decide +kernel

private abbrev Projection (s : Cpu) : Regs × Mem × Val × Option MsErr := (s.regs, s.mem, s.rip, s.ms)

@[local simp] theorem qMask (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes

theorem load_qword (s : Cpu) (dst base : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step (loadWord dst base n len) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get base + n))
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [loadWord, step_mov s _ _ _ live rfl rfl]
  simp [Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem store_qword (s : Cpu) (base : GPR) (n : Val) (src : GPR) (len : Nat) (live : s.ms = none) :
    step (saveWord base n src len) s = {s with
      mem := s.mem.writeSize .q (s.regs.get base + n) (s.regs.get src)
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [saveWord, step_mov s _ _ _ live rfl rfl]
  simp [Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Value.trunc]

theorem clamp_low (s : Cpu) (live : s.ms = none) :
    Projection (step clampLow s) =
      (s.regs.set .rax (s.regs.get .rax &&& 0xfffffffffffffff8#64), s.mem, s.rip + 4, none) := by
  simp (config := {decide := true}) [clampLow, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView]

theorem clear_high (s : Cpu) (live : s.ms = none) :
    Projection (step (btr63 .rax) s) =
      (s.regs.set .rax (s.regs.get .rax &&& 0x7fffffffffffffff#64), s.mem, s.rip + 5, none) := by
  simp (config := {decide := true}) [btr63, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView]

theorem clamp_high (s : Cpu) (live : s.ms = none) :
    Projection (step setHigh s) =
      (s.regs.set .rax (s.regs.get .rax ||| 0x4000000000000000#64), s.mem, s.rip + 5, none) := by
  simp (config := {decide := true}) [setHigh, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView]

end Crypto.X25519.Ladder.X86_64
