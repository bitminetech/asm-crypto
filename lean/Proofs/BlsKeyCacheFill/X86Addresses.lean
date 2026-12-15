import Proofs.BlsKeyCacheFill.X86Locate
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.BlsKeyCacheFill.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (load_word_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000

def inputAt (s : Cpu) := s.mem.readSize .q (s.regs.get .r12 + 8#64) * s.regs.get .rbp +
  s.regs.get .rbx

def slotAt (s : Cpu) := 152#64 * s.regs.get .rbp +
  s.mem.readSize .q (s.regs.get .r12 + 16#64) + s.regs.get .r12

structure Located (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 30#64
  memory : t.mem = s.mem
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  index : t.regs.get .rbp = s.regs.get .rbp
  cache : t.regs.get .r12 = s.regs.get .r12
  stop : t.regs.get .r13 = s.regs.get .r13
  keys : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .r14 = inputAt s
  entry : t.regs.get .r15 = slotAt s

theorem multiply (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step ⟨.imulr .q d (.reg r) none,4⟩ s =
      let a := s.regs.get d
      let b := s.regs.get r
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      {t with flags := Flags.mulFlags (Value.imulOverflow .q a b) sf zf af pf s.flags,
              regs := s.regs.set d (a*b), rip := s.rip + 4#64} := by
  simp (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    imul_low,imulrEncodable,Cpu.undefBit,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.writeView_q]

theorem add_register (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.reg r),3⟩ s =
      {s with regs := s.regs.set d (s.regs.get d + s.regs.get r),
              flags := Flags.add .q (s.regs.get d) (s.regs.get r) s.flags, rip := s.rip + 3#64} := by
  rw [step_add_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult]

theorem offset_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r15) (.mem (fromReg .r12 16)),5⟩ s =
      let off := s.mem.readSize .q (s.regs.get .r12+16#64)
      {s with regs := s.regs.set .r15 (s.regs.get .r15 + off),
              rip := s.rip + 5#64, flags := Flags.add .q (s.regs.get .r15) off s.flags} := by
  simp [fromReg,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,
    Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem,Operand.locked,Ea.addr,Ea.offset,
    Cpu.readMem,Flags.addResult,Value.trunc_q,Value.writeView_q]

theorem size_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r15) (.imm 152),6⟩ s =
      {s with regs := s.regs.set .r15 152#64,rip := s.rip + 6#64} := by
  rw [step_mov_reg_imm _ _ _ live]
  rfl

theorem address_effect (s : Cpu) (live : s.ms = none) : Located s (execute addresses s) := by
  simp only [addresses,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,multiply _ .r14 .rbp (by exact live),
    add_register _ .r14 .rbx (by exact live),size_effect _ (by exact live),
    multiply _ .r15 .rbp (by exact live),offset_effect _ (by exact live),
    add_register _ .r15 .r12 (by exact live)]
  constructor <;> simp (config := {decide := true}) [inputAt,slotAt,Cpu.undefBit,Regs.get_set_same,
    Regs.get_set_ne,live,BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.X86_64
