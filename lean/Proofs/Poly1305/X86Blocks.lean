import Proofs.Poly1305.X86BlockMultiply
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.X86_64.TailCopy

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnCode restoredState)
open Crypto.X86_64 (byteView byteView_write64)

def stackOperand (off : Word) : Operand := .mem (fromReg .rsp off)
def stackByte (base : GPR) : Operand := .mem {base := some base, index := some .rdx}

def controlOperand (off : Word) : Operand := .mem (fromReg .rdx off)

def loadPad : Instr := ⟨.mov .q (.reg .rcx) (controlOperand 8#64), 4⟩

def blocksEnter : List Instr :=
  saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 24#64), 4⟩, loadPad,
     ⟨.mov .q (stackOperand 16#64) (.reg .rcx), 5⟩,
     ⟨.mov .q (.reg .rcx) (controlOperand 0#64), 3⟩,
     ⟨.mov .q (.reg .r8) (stateOperand 0#64), 3⟩,
     ⟨.mov .q (.reg .r9) (stateOperand 8#64), 4⟩,
     ⟨.mov .q (.reg .r10) (stateOperand 16#64), 4⟩,
     ⟨.mov .q (.reg .r11) (stateOperand 24#64), 4⟩,
     ⟨.mov .q (.reg .rbx) (stateOperand 32#64), 4⟩,
     ⟨.mov .q (.reg .rbp) (stateOperand 40#64), 4⟩]

def zeroGuard : List Instr :=
  [⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩, ⟨.jcc .e 187#64, 6⟩]

def fullGuard : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.imm 16#64), 4⟩, ⟨.jcc .ae 42#64, 2⟩]

def clearTail : List Instr :=
  [⟨.mov .q (stackOperand 0#64) (.imm 0#64), 8⟩,
   ⟨.mov .q (stackOperand 8#64) (.imm 0#64), 9⟩,
   ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩]

def copyLoad : Instr := ⟨.movx .zero .d .b .rax (stackByte .rsi), 4⟩
def copyStore : Instr := ⟨.mov .b (stackByte .rsp) (.reg .rax), 3⟩
def copyIncrement : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
def copyCompare : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩

def copyTailByte : List Instr := [copyLoad, copyStore, copyIncrement, copyCompare, ⟨.jcc .b (-15#64), 2⟩]

def selectTail : List Instr := [⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩, ⟨.mov .d (.reg .rcx) (.imm 16#64), 5⟩]

def blockAdvance : List Instr :=
  [⟨.bin .add .q (.reg .rsi) (.imm 16#64), 4⟩, ⟨.bin .sub .q (.reg .rcx) (.imm 16#64), 4⟩]

def repeatBlocks : Instr := ⟨.jmp (.rel (-196#64)), 5⟩

def blocksStore : List Instr :=
  [⟨.mov .q (stateOperand 0#64) (.reg .r8), 3⟩,
   ⟨.mov .q (stateOperand 8#64) (.reg .r9), 4⟩,
   ⟨.mov .q (stateOperand 16#64) (.reg .r10), 4⟩]

def blocksStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

def blocksFinish : List Instr := blocksStore ++ blocksStatus :: returnCode 24#64 4

def blocksProgram : List Instr :=
  blocksEnter ++ zeroGuard ++ fullGuard ++ clearTail ++ copyTailByte ++ selectTail ++ blockAdd ++ blockAdvance ++
    blockMultiply ++ blockFold ++ [repeatBlocks] ++ blocksFinish

theorem blocks_program_decoded : blocksInstructions.mapM decodeChunk = some blocksProgram := by decide +kernel

def stackFloor (s : Cpu) : Word := s.regs.get .rsp - 72#64
def remaining (s : Cpu) : Nat := (s.regs.get .rcx).toNat

set_option maxHeartbeats 1700000 in
theorem zero_guard (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 196#64) = true) :
    let out := execute zeroGuard s
    out.rip = (if s.regs.get .rcx = 0#64 then s.rip + 196#64 else s.rip + 9#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  have next : canonical (s.rip + 3#64 + 6#64 + 187#64) = true := by simpa [BitVec.add_assoc] using target
  simp (config := {decide := true}) [zeroGuard, execute, step, Cpu.stopped, live, Cpu.setFlags, Cpu.setRip,
    Cpu.setRipChecked, Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, BitVec.add_assoc, next, target]
  all_goals split <;> simp_all

set_option maxHeartbeats 1700000 in
theorem full_guard (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 48#64) = true) :
    let out := execute fullGuard s
    out.rip = s.rip + (if 16 ≤ remaining s then 48#64 else 6#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [fullGuard, execute, step, Cpu.stopped, live, Cpu.setFlags, Cpu.setRip,
    Cpu.setRipChecked, Cpu.readOperand, Cpu.getReg, Cc.eval, Flags.sub, Flags.subCF, Value.uval, remaining,
    BitVec.add_assoc, target]
  all_goals split <;> simp_all

private theorem move_d_step (s : Cpu) (dst src : Operand) (len : Nat)
    (live : s.ms = none) (safe : wellFormed2 dst src = true)
    (unlocked : (Op.mov .d dst src).lockIllegal = false) :
    step ⟨.mov .d dst src, len⟩ s =
      (s.writeOperand .d (s.rip + BitVec.ofNat 64 len) dst
        (s.readOperand .d (s.rip + BitVec.ofNat 64 len) src)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp only [step, Cpu.stopped, live, Option.isSome_none, safe, unlocked, Bool.not_true,
    Bool.false_eq_true, if_false]

private theorem clear_index_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s =
      let (af, after) := s.undefBit
      ((after.setFlags (Flags.logic .d 0#64 af s.flags)).setReg .d .rdx 0#64).setRip (s.rip + 2#64) := by
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, wellFormed2, Operand.isMem, Value.trunc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem clear_tail (s : Cpu) (live : s.ms = none) :
    let out := execute clearTail s
    let sp := s.regs.get .rsp
    byteView out.mem = ((byteView s.mem).write64 sp 0#64).write64 (sp + 8#64) 0#64 ∧
      out.rip = s.rip + 19#64 ∧ out.regs = s.regs.set .rdx 0#64 ∧ out.ms = none := by
  simp (config := {decide := true}) [clearTail, execute, step_mov, clear_index_step, live, Cpu.stopped, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, stackOperand, fromReg, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask,
    byteView_write64, BitVec.add_assoc, BitVec.add_comm]
  rw [show 2#64 + (9#64 + (s.rip + 8#64)) = s.rip + (2#64 + (9#64 + 8#64)) by ac_rfl]
  rfl

private theorem truncate_byte (v : Val) : Value.trunc .b v = (v.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.trunc, BitVec.getLsbD_and, Size.mask_getLsbD, Size.bits,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Bool.and_comm]
  rfl

theorem copy_load_step (s : Cpu) (live : s.ms = none) :
    step copyLoad s =
      { s with
        regs := s.regs.set .rax ((s.mem.read (s.regs.get .rsi + s.regs.get .rdx)).setWidth 64)
        rip := s.rip + 4#64 } := by
  simp [copyLoad, stackByte, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Scale.toVal, Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView,
    truncate_byte, Crypto.X86_64.trunc32]

theorem copy_store_step (s : Cpu) (live : s.ms = none) :
    step copyStore s = { s with
      mem := s.mem.write (s.regs.get .rsp + s.regs.get .rdx) ((s.regs.get .rax).setWidth 8)
      rip := s.rip + 3#64 } := by
  simp [copyStore, stackByte, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Mem.writeSize,
    Size.bytes, Mem.writeN, truncate_byte]

theorem copy_increment_step (s : Cpu) (live : s.ms = none) :
    step copyIncrement s = { s with
      regs := s.regs.set .rdx (s.regs.get .rdx + 1#64)
      flags := Flags.inc .q (s.regs.get .rdx) s.flags
      rip := s.rip + 3#64 } := by
  simp [copyIncrement, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.writeView]

theorem copy_compare_step (s : Cpu) (live : s.ms = none) :
    step copyCompare s = { s with
      flags := Flags.sub .q (s.regs.get .rdx) (s.regs.get .rcx) s.flags
      rip := s.rip + 3#64 } := by
  simp [copyCompare, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3900000 in
theorem copy_tail_byte (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    let i := s.regs.get .rdx
    let out := execute copyTailByte s
    out.mem = s.mem.write (s.regs.get .rsp + i) (s.mem.read (s.regs.get .rsi + i)) ∧
      out.regs.get .rdx = i + 1#64 ∧
      out.rip = (if (i + 1#64).toNat < remaining s then s.rip else s.rip + 15#64) ∧
      out.ms = none ∧ ∀ r, r ≠ .rdx → r ≠ .rax → out.regs.get r = s.regs.get r := by
  let ready := execute [copyLoad, copyStore, copyIncrement, copyCompare] s
  have readyEffects : ready.mem = s.mem.write (s.regs.get .rsp + s.regs.get .rdx)
        (s.mem.read (s.regs.get .rsi + s.regs.get .rdx)) ∧
      ready.regs = (s.regs.set .rax ((s.mem.read (s.regs.get .rsi + s.regs.get .rdx)).setWidth 64)).set
        .rdx (s.regs.get .rdx + 1#64) ∧
      ready.rip = s.rip + 13#64 ∧ ready.ms = none ∧
      ready.flags.cf = decide ((s.regs.get .rdx + 1#64).toNat < remaining s) := by
    simp (config := {decide := true}) [ready, execute, copy_load_step, copy_store_step, copy_increment_step,
      copy_compare_step, live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Flags.sub, Flags.subCF,
      Value.uval, remaining]
  obtain ⟨mem, regs, pc, running, carry⟩ := readyEffects
  have branch : canonical (ready.rip + 2#64 + (-15#64)) = true := by
    simpa [pc, BitVec.add_assoc] using target
  have done : execute copyTailByte s = step ⟨.jcc .b (-15#64), 2⟩ ready := rfl
  dsimp only
  rw [done, Crypto.X86_64.branch_run ready .b 2 (-15#64) running branch]
  simp [mem, regs, pc, running, carry, Cc.eval, Regs.get_set_same, BitVec.add_assoc]
  all_goals (intro r nr na; simp [Regs.get_set_ne, Ne.symm nr, Ne.symm na])

private theorem noMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := by bv_kernel

theorem select_tail (s : Cpu) (live : s.ms = none) :
    let out := execute selectTail s
    out.rip = s.rip + 8#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs = (s.regs.set .rsi (s.regs.get .rsp)).set .rcx 16#64 := by
  simp (config := {decide := true}) [selectTail, execute, step_mov, move_d_step, live, Cpu.stopped, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, Size.mask, noMask, BitVec.add_assoc]

set_option maxHeartbeats 2800000 in
theorem advance_block (s : Cpu) (live : s.ms = none) :
    let out := execute blockAdvance s
    out.rip = s.rip + 8#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs = (s.regs.set .rsi (s.regs.get .rsi + 16#64)).set .rcx (s.regs.get .rcx - 16#64) := by
  simp (config := {decide := true}) [blockAdvance, execute, step_add_operand, step_sub_reg_imm, live, Cpu.stopped, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.addResult, Flags.subResult,
    Value.trunc, Value.writeView, Size.mask, noMask, addWord_add, BitVec.add_assoc]

end Crypto.Poly1305.X86_64
