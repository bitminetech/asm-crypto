import Proofs.BlsFp2Sqrt.X86CompareLoop

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)

def source (r : GPR) (offset : Val) : Operand := .mem { base := some r, disp := offset }

def load (dst src : GPR) (offset : Val) (bytes : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (source src offset), bytes⟩

def store (dst src : GPR) (offset : Val) (bytes : Nat) : Instr :=
  ⟨.mov .q (source dst offset) (.reg src), bytes⟩

def cmove (dst src : GPR) : Instr := ⟨.cmov .e .q dst (.reg src), 4⟩

def selectDeltaWord (i : Nat) : List Instr :=
  [load .rdx .rbp (BitVec.ofNat 64 (8*i)) 4,
    load .rsi .rsp (BitVec.ofNat 64 (48+8*i)) 5, cmove .rsi .rdx,
    store .rsp .rsi (BitVec.ofNat 64 (48+8*i)) 5]

def deltaPacket : List Instr := (List.range 6).flatMap selectDeltaWord

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
theorem delta_image : CodePacket 233 deltaPacket := checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)

theorem read_step (s : Cpu) (dst src : GPR) (offset : Val) (n : Nat) (live : s.ms = none) :
    step (load dst src offset n) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src + offset)), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [load, source, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView_q]

theorem write_step (s : Cpu) (dst src : GPR) (offset : Val) (n : Nat) (live : s.ms = none) :
    step (store dst src offset n) s = {s with
      mem := s.mem.writeSize .q (s.regs.get dst + offset) (s.regs.get src), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [store, source, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip]

theorem cmove_step (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (cmove dst src) s = { s with
      regs := s.regs.set dst (if s.flags.zf then s.regs.get src else s.regs.get dst)
      rip := s.rip + 4#64 } := by
  simp [cmove, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q]

structure DeltaSelected (s t : Cpu) (i : Nat) : Prop where
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (48+8*i))
    (if s.flags.zf then s.mem.readSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8*i))
      else s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (48+8*i)))
  pc : t.rip = s.rip + 18#64
  flags : t.flags = s.flags
  active : t.ms = none
  other : ∀ r, r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r

set_option maxRecDepth 15000 in
theorem choose_delta (s : Cpu) (i : Nat) (live : s.ms = none) :
    DeltaSelected s (execute (selectDeltaWord i) s) i := by
  simp only [selectDeltaWord, execute, List.foldl_cons, List.foldl_nil]
  rw [read_step _ .rdx _ _ _ live, read_step _ .rsi _ _ _ (by exact live), cmove_step _ _ _ (by exact live),
    write_step _ _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]
  intro r a b
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b)]

end Crypto.BlsFp2Sqrt.X86_64
