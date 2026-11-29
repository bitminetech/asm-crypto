import Proofs.Keccak256.X86Zeroing
import Proofs.HKDFSHA256.X86ExpandSeedCode
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers load_word q_trunc storeSteps storeWord)
open Crypto.HKDFSHA256.X86_64 (store_reg store_imm subtract_imm)

def prologue : List Instr :=
  saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 440#64), 7⟩]

def header : List Instr :=
  [⟨.mov .q (.mem { base := some .rsp, disp := 424#64 }) (.reg .rsi), 8⟩,
   ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8#64 }), 4⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 16#64 }), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
   ⟨.mov .q (.mem { base := some .rsp, disp := 400#64 }) (.reg .rax), 8⟩,
   ⟨.mov .q (.mem { base := some .rsp, disp := 408#64 }) (.reg .rcx), 8⟩,
   ⟨.mov .q (.mem { base := some .rsp, disp := 416#64 }) (.imm 0#64), 12⟩]

def zeroSetup : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩,
   ⟨.mov .d (.reg .rcx) (.imm 25#64), 5⟩]

def blockGuard : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 408#64 }), 8⟩,
   ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 400#64 }), 8⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 136#64), 7⟩,
   ⟨.jcc .ae 87#64, 2⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 22000000 in
theorem entry_decoded :
    [0, 1, 2, 4, 6, 8, 10, 17, 25, 29, 33, 36, 44, 52, 64, 66, 69].map decodeAt =
      (prologue ++ header ++ zeroSetup).map some := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 17000000 in
theorem guard_decoded :
    [77, 85, 93, 100].map decodeAt = blockGuard.map some := by decide +kernel

def saved (cpu : Cpu) : Cpu := saveSlots.foldl saveRegister cpu

def entered (cpu : Cpu) : Cpu :=
  let pushed := saved cpu
  { pushed with
    regs := pushed.regs.set .rsp (pushed.regs.get .rsp - 440#64)
    flags := Flags.sub .q (pushed.regs.get .rsp) 440#64 pushed.flags
    rip := pushed.rip + 7#64 }

theorem prologue_effect (cpu : Cpu) (live : cpu.ms = none) :
    runRoundCode prologue cpu = entered cpu := by
  have pushes := run_save_registers saveSlots cpu live
  have savedLive : (saved cpu).ms = none := by
    simp [saved, saveSlots, saveRegister, live]
  change X86.run prologue cpu = entered cpu
  unfold prologue
  have appended (a b : List Instr) (s : Cpu) : X86.run (a ++ b) s = X86.run b (X86.run a s) := by
    simp [X86.run, List.foldl_append]
  rw [appended, pushes]
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 440#64), 7⟩ (saved cpu) = _
  exact subtract_imm _ _ _ _ savedLive

theorem prologue_registers (cpu : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (entered cpu).regs.get .rsp = cpu.regs.get .rsp - 488#64 ∧
      (entered cpu).rip = cpu.rip + 17#64 ∧ (entered cpu).ms = cpu.ms ∧
      (entered cpu).flags.df = cpu.flags.df ∧ (entered cpu).regs.get r = cpu.regs.get r := by
  simp (config := { decide := true }) [entered, saved, saveSlots, saveRegister, BitVec.add_assoc,
    BitVec.sub_sub, Flags.sub, Flags.fromResult, Regs.get_set_ne _ _ _ _ (Ne.symm other)]

theorem reg_add (cpu : Cpu) (dest src : GPR) (len : Nat) (live : cpu.ms = none) :
    step ⟨.bin .add .q (.reg dest) (.reg src), len⟩ cpu =
      { cpu with
        regs := cpu.regs.set dest (cpu.regs.get dest + cpu.regs.get src)
        flags := Flags.add .q (cpu.regs.get dest) (cpu.regs.get src) cpu.flags
        rip := cpu.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult, q_trunc]

private theorem reg_mov (cpu : Cpu) (dest src : GPR) (len : Nat) (live : cpu.ms = none) :
    step ⟨.mov .q (.reg dest) (.reg src), len⟩ cpu =
      { cpu with regs := cpu.regs.set dest (cpu.regs.get src), rip := cpu.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, q_trunc]

theorem load_reg (cpu : Cpu) (dest src : GPR) (off : Val) (len : Nat) (live : cpu.ms = none) :
    step ⟨.mov .q (.reg dest) (.mem { base := some src, disp := off }), len⟩ cpu =
      { cpu with
        regs := cpu.regs.set dest (cpu.mem.readSize .q (cpu.regs.get src + off))
        rip := cpu.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Ea.addr, Ea.offset]

theorem zero_r32 (cpu : Cpu) (r : GPR) (live : cpu.ms = none) :
    step ⟨.bin .xor .d (.reg r) (.reg r), 2⟩ cpu =
      { cpu.undefBit.2 with
        regs := cpu.regs.set r 0#64
        flags := Flags.logic .d 0#64 cpu.undefBit.1 cpu.flags
        rip := cpu.rip + 2#64 } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc]

def savedDigest (cpu : Cpu) : Mem := cpu.mem.writeSize .q (cpu.regs.get .rsp + 424#64) (cpu.regs.get .rsi)

theorem header_effect (cpu : Cpu) (live : cpu.ms = none)
    (offset : (savedDigest cpu).readSize .q (cpu.regs.get .rdi + 8#64) =
      cpu.mem.readSize .q (cpu.regs.get .rdi + 8#64))
    (count : (savedDigest cpu).readSize .q (cpu.regs.get .rdi + 16#64) =
      cpu.mem.readSize .q (cpu.regs.get .rdi + 16#64)) :
    let next := runRoundCode header cpu
    let frame := cpu.regs.get .rsp
    let message := cpu.regs.get .rdi
    next.rip = cpu.rip + 47#64 ∧ next.ms = none ∧ next.flags.df = cpu.flags.df ∧
      next.regs.get .rsp = frame ∧
      next.mem = ((((savedDigest cpu).writeSize .q (frame + 400#64)
        (message + cpu.mem.readSize .q (message + 8#64))).writeSize .q
          (frame + 408#64) (cpu.mem.readSize .q (message + 16#64))).writeSize .q (frame + 416#64) 0#64) := by
  have digest (cpu : Cpu) : cpu.mem.writeSize .q (cpu.regs.get .rsp + 424#64) (cpu.regs.get .rsi) =
      savedDigest cpu := rfl
  simp (config := { decide := true }) [runRoundCode, header, store_reg, store_imm, load_reg, reg_add,
    live, Regs.get_set_ne, digest, offset, count, Flags.add, Flags.fromResult, BitVec.add_assoc]
  rw [BitVec.add_comm (cpu.mem.readSize .q (cpu.regs.get .rdi + 8#64)) (cpu.regs.get .rdi)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem zero_setup_effect (cpu : Cpu) (live : cpu.ms = none) :
    let next := runRoundCode zeroSetup cpu
    next.rip = cpu.rip + 10#64 ∧ next.ms = none ∧ next.flags.df = cpu.flags.df ∧
      next.regs.get .rsp = cpu.regs.get .rsp ∧ next.regs.get .rdi = cpu.regs.get .rsp ∧
      next.regs.get .rcx = 25#64 ∧ next.regs.get .rax = 0#64 ∧ next.mem = cpu.mem := by
  simp (config := { decide := true }) [runRoundCode, zeroSetup, reg_mov, zero_r32,
    X86.step_mov_reg_imm, live, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Flags.logic, Flags.fromResult, Regs.get_set_ne, BitVec.add_assoc]

def guarded (cpu : Cpu) (pc : Val) : Cpu :=
  let frame := cpu.regs.get .rsp
  let length := cpu.mem.readSize .q (frame + 408#64)
  { cpu with
    regs := (cpu.regs.set .rcx length).set .rsi (cpu.mem.readSize .q (frame + 400#64))
    flags := Flags.sub .q length 136#64 cpu.flags
    rip := pc }

set_option maxRecDepth 8192 in
theorem block_guard_effect (base : Val) (cpu : Cpu) (live : cpu.ms = none)
    (pc : cpu.rip = base + 77#64) (target : canonical (base + 189#64) = true) :
    let length := cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64)
    runRoundCode blockGuard cpu = guarded cpu (base + (if 136 ≤ length.toNat then 189 else 102)) := by
  let length := cpu.mem.readSize .q (cpu.regs.get .rsp + 408#64)
  have carry : (Flags.sub .q length 136#64 cpu.flags).cf = decide (length.toNat < 136) := by
    simp [Flags.sub, Flags.subCF, Value.uval, q_trunc]
  let before := guarded cpu (cpu.rip + 23#64)
  have head : runRoundCode (blockGuard.take 3) cpu = before := by
    simp (config := { decide := true }) [runRoundCode, blockGuard, before, guarded, live, load_reg,
      X86.step_cmp_reg_imm, Cpu.getReg, Regs.get_set_ne, q_trunc, BitVec.add_assoc]
  have branchPc : before.rip + 2#64 + 87#64 = base + 189#64 := by
    change cpu.rip + 23#64 + 2#64 + 87#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have fall : before.rip + 2#64 = base + 102#64 := by
    change cpu.rip + 23#64 + 2#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have jump : runRoundCode blockGuard cpu = step ⟨.jcc .ae 87#64, 2⟩ before := by
    have executed : runRoundCode blockGuard cpu = step ⟨.jcc .ae 87#64, 2⟩
        (runRoundCode (blockGuard.take 3) cpu) := rfl
    rw [executed, head]
  have beforeLive : before.ms = none := live
  rw [jump, X86.step_jcc _ _ beforeLive (fun _ => by rw [branchPc]; exact target)]
  have compare : Cc.ae.eval before.flags = decide (136 ≤ length.toNat) := by
    change Bool.not (Flags.sub .q length 136#64 cpu.flags).cf = _
    rw [carry]
    by_cases full : 136 ≤ length.toNat <;> simp [full, show length.toNat < 136 ↔ ¬136 ≤ length.toNat by omega]
  rw [compare, branchPc, fall]
  by_cases full : 136 ≤ length.toNat <;> simp [full, before, guarded, length]

def preparePermutation : List Instr :=
  [⟨.bin .add .q (.reg .rsi) (.imm 136#64), 7⟩,
   ⟨.mov .q (.mem { base := some .rsp, disp := 400#64 }) (.reg .rsi), 8⟩,
   ⟨.bin .sub .q (.mem { base := some .rsp, disp := 408#64 }) (.imm 136#64), 12⟩,
   ⟨.lea .q .rsi { ripRel := true, disp := 0x610#64 }, 7⟩,
   ⟨.mov .d (.reg .rcx) (.imm 24#64), 5⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem prepare_decoded :
    [206, 213, 221, 233, 240].map decodeAt = preparePermutation.map some := by decide +kernel

def preparedMem (cpu : Cpu) : Mem :=
  let frame := cpu.regs.get .rsp
  let afterData := cpu.mem.writeSize .q (frame + 400#64) (cpu.regs.get .rsi + 136#64)
  afterData.writeSize .q (frame + 408#64) (afterData.readSize .q (frame + 408#64) - 136#64)

theorem add_reg_imm (s : Cpu) (r : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg r) (.imm value), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r + value)
        flags := Flags.add .q (s.regs.get r) value s.flags
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult, q_trunc]

private theorem lea_constants (cpu : Cpu) (live : cpu.ms = none) :
    step ⟨.lea .q .rsi { ripRel := true, disp := 0x610#64 }, 7⟩ cpu =
      { cpu with
        regs := cpu.regs.set .rsi (cpu.rip + 0x617#64)
        rip := cpu.rip + 7#64 } := by
  simp [X86.step, Cpu.stopped, live, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem prepare_effect (cpu : Cpu) (live : cpu.ms = none) :
    let next := runRoundCode preparePermutation cpu
    next.rip = cpu.rip + 39#64 ∧
    next.regs.get .rsp = cpu.regs.get .rsp ∧ next.regs.get .rsi = cpu.rip + 0x632#64 ∧
    next.regs.get .rcx = 24#64 ∧ next.ms = none ∧ next.flags.df = cpu.flags.df ∧
    next.mem = preparedMem cpu := by
  have sub_stack (s : Cpu) (live : s.ms = none) :
      step ⟨.bin .sub .q (.mem { base := some .rsp, disp := 408#64 }) (.imm 136#64), 12⟩ s =
        { s with
          mem := s.mem.writeSize .q (s.regs.get .rsp + 408#64)
            (s.mem.readSize .q (s.regs.get .rsp + 408#64) - 136#64)
          flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 408#64)) 136#64 s.flags
          rip := s.rip + 12#64 } := by
    rw [X86.step_sub_mem_imm _ _ _ live rfl]
    simp [Ea.addr, Ea.offset, Flags.subResult, q_trunc]
  simp (config := { decide := true }) [runRoundCode, preparePermutation, add_reg_imm, store_reg, sub_stack,
    lea_constants, X86.step_mov_reg_imm, live, Value.writeView, Value.trunc, Regs.get_set_ne,
    Flags.add, Flags.sub, Flags.fromResult, preparedMem, BitVec.add_assoc]

theorem epilogue_decoded :
    [1774, 1781, 1783, 1785, 1787, 1789, 1790, 1791].map decodeAt =
      (Crypto.HMACSHA256.X86_64.returnCode 440#64 7).map some := by
  set_option maxRecDepth 32768 in
    decide +kernel

end Crypto.Keccak256.X86_64
