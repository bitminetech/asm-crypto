import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86PolyCalls
import Proofs.Poly1305.MarkedTail

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def loadWord (dst base : GPR) (off : Word) (width : Nat) : Instr := ⟨.mov .q (.reg dst) (.mem (fromReg base off)), width⟩
def immediate (dst : GPR) (word : Word) : Instr := ⟨.mov .d (.reg dst) (.imm word), 5⟩
def roundCount (r : GPR) : Instr := ⟨.bin .and .q (.reg r) (.imm (-16#64)), 4⟩
def addReg (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
def indexMemory (base index : GPR) (off : Word) : Operand := .mem {base := some base, index := some index, disp := off}

def leaWord (dst base : GPR) (offset : Word) (len : Nat) : Instr :=
  ⟨.lea .q dst (fromReg base offset), len⟩

def saveWord (base : GPR) (offset : Word) (src : GPR) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg base offset)) (.reg src), len⟩

def storeImmediate (base : GPR) (offset imm : Word) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg base offset)) (.imm imm), len⟩

def macControl (sp : Word) : Word := sp + 80#64

def macControlArgs (pad : Word) : List Instr :=
  [saveWord .rsp 80#64 .rdx 5, storeImmediate .rsp 88#64 pad 9, leaWord .rdx .rsp 80#64 5]

def macHeader : List Instr :=
  [move .rbx .rdi, loadWord .rbp .rsi 8#64 4, addReg .rbp .rsi, loadWord .r13 .rsi 16#64 4,
   move .r12 .rdx, move .rsi .rsp, move .rdi .rbx]

def macFullArgs : List Instr :=
  [move .rdi .rsp, move .rsi .rbp, move .rdx .r13, roundCount .rdx] ++ macControlArgs 1#64

def macTailGuard : List Instr :=
  [move .r14 .r13, ⟨.bin .and .q (.reg .r14) (.imm 15#64), 4⟩, ⟨.jcc .e 89#64, 2⟩]

def macTailSetup : List Instr :=
  [⟨.mov .q (stackOperand 64#64) (.imm 0#64), 9⟩,
   ⟨.mov .q (stackOperand 72#64) (.imm 0#64), 9⟩,
   move .rsi .r13, roundCount .rsi, addReg .rsi .rbp, ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]

def macTailCopy : List Instr :=
  [⟨.movx .zero .d .b .rax (indexMemory .rsi .rcx 0#64), 4⟩,
   ⟨.mov .b (indexMemory .rsp .rcx 64#64) (.reg .rax), 4⟩,
   ⟨.un .inc .q (.reg .rcx), 3⟩, ⟨.bin .cmp .q (.reg .rcx) (.reg .r14), 3⟩,
   ⟨.jcc .b (-16#64), 2⟩]

def macTailArgs : List Instr :=
  [⟨.mov .b (indexMemory .rsp .r14 64#64) (.imm 1#64), 6⟩, move .rdi .rsp,
   ⟨.lea .q .rsi (fromReg .rsp 64#64), 5⟩, immediate .rdx 16#64] ++ macControlArgs 0#64

def macEmitArgs : List Instr := [move .rdi .rsp, move .rsi .r12]
def macSuccess : List Instr := [immediate .rax 0#64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem mac_fragments_checked :
    checkFragment macInstructions 0xe macHeader = true ∧
    checkFragment macInstructions 0x2a macFullArgs = true ∧
    checkFragment macInstructions 0x4f macTailGuard = true ∧
    checkFragment macInstructions 0x58 macTailSetup = true ∧
    checkFragment macInstructions 0x76 macTailCopy = true ∧
    checkFragment macInstructions 0x86 macTailArgs = true ∧
    checkFragment macInstructions 0xb1 macEmitArgs = true ∧
    checkFragment macInstructions 0xbc macSuccess = true := by decide +kernel

theorem move_effect (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (move dst src) s = { s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64 } := by
  rw [move, step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.writeView_q]

theorem immediate_effect (s : Cpu) (dst : GPR) (word : Word) (fit : Value.trunc .d word = word) (live : s.ms = none) :
    step (immediate dst word) s = { s with regs := s.regs.set dst word, rip := s.rip + 5#64 } := by
  rw [immediate, step_mov_reg_imm _ _ _ live, fit]
  simp [Value.writeView, fit]

theorem load_word_effect (s : Cpu) (dst base : GPR) (off : Word) (width : Nat) (live : s.ms = none) :
    step (loadWord dst base off width) s = { s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get base + off))
      rip := s.rip + BitVec.ofNat 64 width } := by
  rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.readMem, fromReg, Ea.addr, Ea.offset, Value.writeView_q, BitVec.add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem mac_header_effect (s : Cpu) (live : s.ms = none) :
    let out := execute macHeader s
    out.rip = s.rip + 23#64 ∧ out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rbp = s.regs.get .rsi + s.mem.readSize .q (s.regs.get .rsi + 8#64) ∧
      out.regs.get .r13 = s.mem.readSize .q (s.regs.get .rsi + 16#64) ∧ out.regs.get .r12 = s.regs.get .rdx ∧
      out.regs.get .rsi = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rdi := by
  simp only [macHeader, addReg, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, load_word_effect, step_add_reg_reg, Live, live,
    Cpu.getReg, Value.writeView_q, Flags.addResult, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    if_false, BitVec.add_assoc, BitVec.reduceAdd, true_and, and_true]
  all_goals first | rfl | ac_rfl

theorem mac_emit_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute macEmitArgs s
    out.mem = s.mem ∧ out.rip = s.rip + 6#64 ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rsp ∧
      out.regs.get .rsi = s.regs.get .r12 := by
  simp only [macEmitArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc, live]

theorem save_word_effect (s : Cpu) (base : GPR) (offset : Word) (src : GPR) (len : Nat) (live : s.ms = none) :
    step (saveWord base offset src len) s = { s with
      mem := s.mem.writeSize .q (s.regs.get base + offset) (s.regs.get src)
      rip := s.rip + BitVec.ofNat 64 len } := by
  rw [saveWord, step_mov_mem_reg _ _ _ live rfl]
  simp [Cpu.getReg, Value.trunc_q, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

theorem store_immediate_effect (s : Cpu) (base : GPR) (offset imm : Word) (len : Nat) (live : s.ms = none) :
    step (storeImmediate base offset imm len) s = { s with
      mem := s.mem.writeSize .q (s.regs.get base + offset) imm
      rip := s.rip + BitVec.ofNat 64 len } := by
  rw [storeImmediate, step_mov s _ _ _ live rfl rfl]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, BitVec.add_comm]

theorem lea_word_effect (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) (live : s.ms = none) :
    step (leaWord dst base offset len) s =
      {s with regs := s.regs.set dst (s.regs.get base + offset), rip := s.rip + BitVec.ofNat 64 len} := by
  rw [leaWord, step_lea _ _ _ live]
  all_goals simp [fromReg, Ea.offset, Value.writeView_q, BitVec.add_comm]

private theorem immediate_word (r : GPR) (n : Word) (len : Nat) (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .and .q (.reg r) (.imm n), len⟩ s =
      let after := s.undefBit
      { after.2 with
        regs := s.regs.set r (s.regs.get r &&& n)
        flags := Flags.logic .q (s.regs.get r &&& n) after.1 s.flags
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, Cpu.undefBit]

theorem round_count_effect (r : GPR) (s : Cpu) (live : s.ms = none) :
    step (roundCount r) s =
      let after := s.undefBit
      { after.2 with
        regs := s.regs.set r (s.regs.get r &&& (-16#64))
        flags := Flags.logic .q (s.regs.get r &&& (-16#64)) after.1 s.flags
        rip := s.rip + 4#64 } :=
  immediate_word _ _ _ _ live

def macControlMemory (mem : Mem) (sp count pad : Word) : Mem :=
  (mem.writeSize .q (macControl sp) count).writeSize .q (sp + 88#64) pad

theorem mac_full_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute macFullArgs s
    out.mem = macControlMemory s.mem (s.regs.get .rsp) (s.regs.get .r13 &&& (-16#64)) 1#64 ∧
      out.rip = s.rip + 32#64 ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rsp ∧
      out.regs.get .rsi = s.regs.get .rbp ∧ out.regs.get .rdx = macControl (s.regs.get .rsp) ∧
      out.regs.get .rbp = s.regs.get .rbp ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      out.regs.get .r12 = s.regs.get .r12 := by
  simp (config := {decide := true}) [macFullArgs, macControlArgs, macControlMemory, macControl, execute,
    move_effect, round_count_effect, save_word_effect, store_immediate_effect, lea_word_effect,
    live, Cpu.undefBit, Regs.get_set_ne, BitVec.add_assoc, Value.trunc, Size.mask]

def macTailCount (s : Cpu) : Nat := (s.regs.get .r14).toNat
def macTailTarget (s : Cpu) : Word := s.regs.get .rsp + 64#64
def macTailSource (s : Cpu) : Word := s.regs.get .rsi

theorem mac_tail_guard_effect (s : Cpu) (live : s.ms = none) (branch : canonical (s.rip + 98#64) = true) :
    let out := execute macTailGuard s
    out.mem = s.mem ∧ out.rip = s.rip + (if (s.regs.get .r13 &&& 15#64) = 0#64 then 98#64 else 9#64) ∧
      out.ms = none ∧ out.regs = s.regs.set .r14 (s.regs.get .r13 &&& 15#64) := by
  let ready := execute (macTailGuard.take 2) s
  have effect : ready.mem = s.mem ∧ ready.rip = s.rip + 7#64 ∧ ready.ms = none ∧
      ready.regs = s.regs.set .r14 (s.regs.get .r13 &&& 15#64) ∧
      ready.flags.zf = ((s.regs.get .r13 &&& 15#64) == 0#64) := by
    simp (config := {decide := true}) [ready, macTailGuard, execute, move_effect, immediate_word, live,
      Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]
  obtain ⟨mem, pc, running, regs, zero⟩ := effect
  have target : canonical (ready.rip + 2#64 + 89#64) = true := by simpa [pc, BitVec.add_assoc] using branch
  have done : execute macTailGuard s = step ⟨.jcc .e 89#64, 2⟩ ready := rfl
  dsimp only
  rw [done, Crypto.X86_64.branch_run ready .e 2 89#64 running target]
  simp [mem, pc, running, regs, zero, Cc.eval, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

private theorem truncate_byte (v : Val) : Value.trunc .b v = (v.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.trunc, BitVec.getLsbD_and, Size.mask_getLsbD, Size.bits,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Bool.and_comm]
  rfl

private theorem mac_copy_load (s : Cpu) (live : s.ms = none) :
    step macTailCopy[0] s = { s with
      regs := s.regs.set .rax ((s.mem.read (s.regs.get .rsi + s.regs.get .rcx)).setWidth 64)
      rip := s.rip + 4#64 } := by
  simp [macTailCopy, indexMemory, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg,
    Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView,
    truncate_byte, Crypto.X86_64.trunc32]

private theorem mac_copy_store (s : Cpu) (live : s.ms = none) :
    step macTailCopy[1] s = { s with
      mem := s.mem.write (macTailTarget s + s.regs.get .rcx) ((s.regs.get .rax).setWidth 8)
      rip := s.rip + 4#64 } := by
  simp [macTailCopy, indexMemory, macTailTarget, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal,
    Mem.writeSize, Size.bytes, Mem.writeN, truncate_byte]
  rw [show (s.regs.get .rsp + s.regs.get .rcx + 64#64) =
    s.regs.get .rsp + 64#64 + s.regs.get .rcx by ac_rfl]

private theorem mac_copy_increment (s : Cpu) (live : s.ms = none) :
    step macTailCopy[2] s = { s with
      regs := s.regs.set .rcx (s.regs.get .rcx + 1#64)
      flags := Flags.inc .q (s.regs.get .rcx) s.flags
      rip := s.rip + 3#64 } := by
  simp [macTailCopy, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.writeView]

private theorem mac_copy_compare (s : Cpu) (live : s.ms = none) :
    step macTailCopy[3] s = { s with
      flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .r14) s.flags
      rip := s.rip + 3#64 } := by
  simp [macTailCopy, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem mac_tail_copy_effect (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    let i := s.regs.get .rcx
    let out := execute macTailCopy s
    out.mem = s.mem.write (macTailTarget s + i) (s.mem.read (macTailSource s + i)) ∧
      out.regs.get .rcx = i + 1#64 ∧ out.rip = (if (i + 1#64).toNat < macTailCount s then s.rip else s.rip + 16#64) ∧
      out.ms = none ∧ ∀ r, r ≠ .rcx → r ≠ .rax → out.regs.get r = s.regs.get r := by
  let ready := execute (macTailCopy.take 4) s
  have facts : ready.mem = s.mem.write (macTailTarget s + s.regs.get .rcx)
      (s.mem.read (macTailSource s + s.regs.get .rcx)) ∧
      ready.regs = (s.regs.set .rax ((s.mem.read (macTailSource s + s.regs.get .rcx)).setWidth 64)).set
        .rcx (s.regs.get .rcx + 1#64) ∧
      ready.rip = s.rip + 14#64 ∧ ready.ms = none ∧
      ready.flags.cf = decide ((s.regs.get .rcx + 1#64).toNat < macTailCount s) := by
    have path : macTailCopy.take 4 = [macTailCopy[0], macTailCopy[1], macTailCopy[2], macTailCopy[3]] := by decide
    simp only [ready, path, execute, List.foldl_cons, List.foldl_nil]
    simp (config := {decide := true}) [mac_copy_load, mac_copy_store, live, macTailTarget, macTailSource,
      macTailCount, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, mac_copy_increment,
      mac_copy_compare, Value.uval, Flags.subCF, Flags.sub]
  obtain ⟨mem, regs, pc, running, carry⟩ := facts
  have branch : canonical (ready.rip + 2#64 + (-16#64)) = true := by simpa [pc, BitVec.add_assoc] using target
  have done : execute macTailCopy s = step ⟨.jcc .b (-16#64), 2⟩ ready := rfl
  dsimp only
  rw [done, Crypto.X86_64.branch_run ready .b 2 (-16#64) running branch]
  simp [mem, regs, pc, running, carry, Cc.eval, Regs.get_set_same, BitVec.add_assoc]
  all_goals (intro r nc na; simp [Regs.get_set_ne, Ne.symm nc, Ne.symm na])

end Crypto.Poly1305.X86_64
