import Proofs.Poly1305.X86Init
import Proofs.Poly1305.Tag
import Proofs.Poly1305.ARM64Emit

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def emitPrefix : List Instr :=
  [⟨.mov .q (.reg .rax) (stateOperand 0#64), 3⟩,
   ⟨.mov .q (.reg .rdx) (stateOperand 8#64), 4⟩,
   ⟨.mov .q (.reg .rcx) (stateOperand 16#64), 4⟩,
   ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩,
   ⟨.bin .add .q (.reg .r8) (.imm 5#64), 4⟩,
   ⟨.bin .adc .q (.reg .r9) (.imm 0#64), 4⟩,
   ⟨.bin .adc .q (.reg .rcx) (.imm 0#64), 4⟩,
   ⟨.bin .test .q (.reg .rcx) (.imm 0xfffffffffffffffc#64), 7⟩,
   ⟨.cmov .ne .q .rax (.reg .r8), 4⟩,
   ⟨.cmov .ne .q .rdx (.reg .r9), 4⟩,
   ⟨.bin .add .q (.reg .rax) (stateOperand 48#64), 4⟩,
   ⟨.bin .adc .q (.reg .rdx) (stateOperand 56#64), 4⟩,
   ⟨.mov .q (keyOperand 0#64) (.reg .rax), 3⟩,
   ⟨.mov .q (keyOperand 8#64) (.reg .rdx), 4⟩,
   ⟨.bin .xor .q (.reg .rax) (.reg .rax), 3⟩]

def emitProgram : List Instr := emitPrefix ++ [returnInstr]

theorem emit_program_decoded : emitInstructions.mapM decodeChunk = some emitProgram := by
  decide +kernel

theorem step_emit_status (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .q (.reg .rax) (.reg .rax), 3⟩ s =
      let (af, out) := s.undefBit
      ((out.setFlags (Flags.logic .q 0#64 af s.flags)).setReg .q .rax 0#64).setRip (s.rip + 3#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.logic]

theorem adc_word (a b : Word) (c : Bool) : Flags.adcResult .q a b c = (addWord a b c).1 := by
  cases c <;> rw [addWord_result] <;> simp [Flags.adcResult, Flags.carryVal]

theorem adc_carry (a b : Word) (c : Bool) (flags : Flags) :
    (Flags.adc .q a b c flags).cf = (addWord a b c).2 := by
  cases c <;> simp [Flags.adc, Flags.adcCF, Value.uval, X86.Size.bits, addWord, radix]

theorem add_carry (a b : Word) (flags : Flags) :
    (Flags.add .q a b flags).cf = (addWord a b false).2 := by
  simp [Flags.add, Flags.addCF, Value.uval, X86.Size.bits, addWord, radix]

private theorem conditional (w : Word) (old : Flags) (af : Bool) :
    (!(Flags.logic .q (w &&& 0xfffffffffffffffc#64) af old).zf) = decide (4 ≤ w.toNat) := by
  change (!((Value.trunc .q (w &&& 0xfffffffffffffffc#64)) == 0#64)) = _
  rw [show Value.trunc .q (w &&& 0xfffffffffffffffc#64) = (w &&& 0xfffffffffffffffc#64) by simp]
  exact Crypto.Poly1305.ARM64.clear_low_bits_test w

theorem step_add_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : (Op.bin .add .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .add .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (addWord a b false).1).setRip (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Flags.addResult, addWord_add]

theorem step_adc_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : (Op.bin .adc .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .adc .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.adc .q a b s.flags.cf s.flags)).setReg .q dst (addWord a b s.flags.cf).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, adc_word]

theorem step_test (s : Cpu) (dst : GPR) (value : Word) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg dst) (.imm value), len⟩ s =
      let (af, after) := s.undefBit
      (after.setFlags (Flags.logic .q (s.regs.get dst &&& value) af s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg]

theorem step_cmov (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.cmov .ne .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if !s.flags.zf then s.regs.get src else s.regs.get dst)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.readOperand, Cpu.getReg]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5200000 in
theorem emit_prefix (s : Cpu) (live : s.ms = none) :
    let m := byteView s.mem
    let p := s.regs.get .rdi
    let tag := s.regs.get .rsi
    let result := emitLimbs (m.read64 p) (m.read64 (p + 8#64)) (m.read64 (p + 16#64))
      (m.read64 (p + 48#64)) (m.read64 (p + 56#64))
    let out := execute emitPrefix s
    byteView out.mem = (m.write64 tag result.1).write64 (tag + 8#64) result.2 ∧ out.ms = none := by
  have noMask (w : Word) : w &&& 0xffffffffffffffff#64 = w := by bv_kernel
  have high (a : Word) (c : Bool) : (addWord a 0#64 c).1 = a + BitVec.ofNat 64 c.toNat := by
    simp [addWord_result]
  simp (config := {decide := true}) [emitPrefix, execute, step_mov, step_add_operand, step_adc_operand, step_test,
    step_cmov, step_emit_status, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip,
    Cpu.undefBit, Cpu.readMem, Cpu.writeMem, stateOperand, keyOperand, fromReg, Ea.addr, Ea.offset,
    Cc.eval, Value.readHigh8, Value.trunc, Value.writeView, X86.Size.mask, noMask, Regs.get_set_ne,
    Regs.get_set_same, byteView_read64, byteView_write64, emitLimbs, addPair,
    adc_carry, add_carry, conditional, high]
  all_goals split <;> simp_all

def emitClobbered : List GPR := [.rax, .rcx, .rdx, .r8, .r9]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5200000 in
theorem emit_prefix_registers (s : Cpu) (live : s.ms = none) :
    let out := execute emitPrefix s
    out.ms = none ∧ (∀ r ∉ emitClobbered, out.regs.get r = s.regs.get r) ∧
      out.xmm = s.xmm ∧ out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧ out.mmx = s.mmx ∧ out.mxcsr = s.mxcsr := by
  simp (config := {decide := true}) [emitPrefix, execute, step_mov, step_add_operand, step_adc_operand, step_test,
    step_cmov, step_emit_status, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
    stateOperand, keyOperand, fromReg, Ea.addr, Ea.offset, Value.trunc, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same]
  intro r preserved
  simp only [emitClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨na, nc, nd, n8, n9⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm nd, Ne.symm n8, Ne.symm n9]

def tagDigit (result : Word × Word) (i : Nat) : Word := if i = 0 then result.1 else result.2

def emitMemory (s : Cpu) : Arm64.Memory :=
  Crypto.HMACSHA256.ARM64.writeWords (byteView s.mem) (s.regs.get .rsi)
    (tagDigit (tagWords (byteView s.mem) (s.regs.get .rdi))) 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5200000 in
private theorem emit_prefix_status (s : Cpu) (live : s.ms = none) :
    (execute emitPrefix s).regs.get .rax = 0#64 := by
  simp (config := {decide := true}) [emitPrefix, execute, step_mov, step_add_operand, step_adc_operand, step_test,
    step_cmov, step_emit_status, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
    stateOperand, keyOperand, fromReg, Ea.addr, Ea.offset, Value.trunc, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same]

attribute [local irreducible] emitPrefix

theorem emit_prefix_memory (s : Cpu) (live : s.ms = none) : byteView (execute emitPrefix s).mem = emitMemory s := by
  rw [(emit_prefix s live).1]
  simp only [emitMemory, Crypto.HMACSHA256.ARM64.writeWords, tagDigit, tagWords, Nat.reduceMul,
    if_pos rfl, if_neg (by decide : ¬1 = 0), BitVec.add_zero]
  rfl

set_option maxHeartbeats 3400000 in
theorem emit_serial (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (apart : ∀ j : Fin 8, 16 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rsi).toNat) :
    let out := execute emitProgram s
    byteView out.mem = emitMemory s ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.ms = none ∧
      (∀ r ∉ .rsp :: emitClobbered, out.regs.get r = s.regs.get r) ∧
      out.xmm = s.xmm ∧ out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧ out.mmx = s.mmx ∧ out.mxcsr = s.mxcsr := by
  let body := execute emitPrefix s
  obtain ⟨ready, preserved, xmm, fs, gs, mmx, mxcsr⟩ := emit_prefix_registers s live
  change body.ms = none at ready
  have stack : body.regs.get .rsp = s.regs.get .rsp := preserved .rsp (by simp [emitClobbered])
  have memory := emit_prefix_memory s live
  have retWord : body.mem.readSize .q (body.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    exact Crypto.HMACSHA256.ARM64.writeWords_outside (byteView s.mem) _ _ 2 _ (apart j)
  have target : canonical (body.mem.readSize .q (body.regs.get .rsp)) = true := retWord ▸ targetCanonical
  have effect := Crypto.ChaCha20.X86_64.return_effect body (by simp [Cpu.stopped, ready]) target
  have finish : execute emitProgram s = step returnInstr body := by
    simp only [emitProgram, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, body]
  dsimp only
  rw [finish, effect]
  refine ⟨memory, retWord, by simp [Regs.get_set_same, stack], ready, ?_, xmm, fs, gs, mmx, mxcsr⟩
  intro r outside
  simp only [List.mem_cons, not_or] at outside
  obtain ⟨sp, scratch⟩ := outside
  simpa [Regs.get_set_ne, Ne.symm sp] using preserved r scratch

set_option maxHeartbeats 3400000 in
theorem emit_status (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (apart : ∀ j : Fin 8, 16 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rsi).toNat) :
    (execute emitProgram s).regs.get .rax = 0#64 := by
  let body := execute emitPrefix s
  have entry := emit_prefix_registers s live
  have active : body.ms = none := entry.1
  have stack : body.regs.get .rsp = s.regs.get .rsp := entry.2.1 .rsp (by simp [emitClobbered])
  have memory := emit_prefix_memory s live
  have retWord : body.mem.readSize .q (body.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 _ (apart j)
  have canonicalReturn : canonical (body.mem.readSize .q (body.regs.get .rsp)) = true := retWord ▸ targetCanonical
  have effect := Crypto.ChaCha20.X86_64.return_effect body (by simp [Cpu.stopped, active]) canonicalReturn
  have finish : execute emitProgram s = step returnInstr body := by
    simp only [emitProgram, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, body]
  rw [finish, effect]
  simpa (config := {decide := true}) only [Regs.get_set_ne] using emit_prefix_status s live

end Crypto.Poly1305.X86_64
