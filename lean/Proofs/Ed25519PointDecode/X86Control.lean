import Proofs.Ed25519PointDecode.X86Entry

namespace Crypto.Ed25519.PointDecode.X86_64

open X86

def stackOperand (offset : Val) : Operand := .mem {base := some .rsp, disp := offset}

def stackImmediate (offset value : Val) : Instr := ⟨.mov .q (stackOperand offset) (.imm value), 12⟩

def initializeConstants : List Instr :=
  [stackImmediate 288 0, stackImmediate 296 0, stackImmediate 304 0, stackImmediate 312 0,
   stackImmediate 320 1, stackImmediate 328 0, stackImmediate 336 0, stackImmediate 344 0]

def selectRoot (offset : Val) (len : Nat) : Instr :=
  ⟨.lea .q .r12 {base := some .rsp, disp := offset}, len⟩

def loadStack (r : GPR) (offset : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg r) (stackOperand offset), len⟩

def xorStack (r : GPR) (offset : Val) : Instr :=
  ⟨.bin .xor .q (.reg r) (stackOperand offset), 8⟩

def orRegister : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩

def compareWords (other : Val) : List Instr :=
  [loadStack .rax 224 8, xorStack .rax other,
   loadStack .rcx 232 8, xorStack .rcx (other + 8), orRegister,
   loadStack .rcx 240 8, xorStack .rcx (other + 16), orRegister,
   loadStack .rcx 248 8, xorStack .rcx (other + 24), orRegister]

def firstCheck : List Instr := compareWords 128 ++ [⟨.jcc .e 112, 2⟩]
def secondCheck : List Instr := compareWords 192 ++ [⟨.jcc .ne 258, 6⟩]

def nonzeroCheck : List Instr :=
  [loadStack .rax 96 5,
   ⟨.bin .or .q (.reg .rax) (stackOperand 104), 5⟩,
   ⟨.bin .or .q (.reg .rax) (stackOperand 112), 5⟩,
   ⟨.bin .or .q (.reg .rax) (stackOperand 120), 5⟩,
   ⟨.jcc .ne 9, 2⟩]

def negativeZero : List Instr :=
  [⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩, ⟨.jcc .ne 181, 6⟩]

def parityCheck : List Instr :=
  [loadStack .rax 96 5,
   ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩, ⟨.jcc .e 44, 2⟩]

def storeOutput (offset : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rbx, disp := offset}) (.reg .rax), len⟩

def outputImmediate (offset value : Val) : Instr :=
  ⟨.mov .q (.mem {base := some .rbx, disp := offset}) (.imm value), 8⟩

def outputCoordinates : List Instr :=
  [loadStack .rax 96 5, storeOutput 0 3,
   loadStack .rax 104 5, storeOutput 8 4,
   loadStack .rax 112 5, storeOutput 16 4,
   loadStack .rax 120 5, storeOutput 24 4,
   loadStack .rax 0 4, storeOutput 32 4,
   loadStack .rax 8 5, storeOutput 40 4,
   loadStack .rax 16 5, storeOutput 48 4,
   loadStack .rax 24 5, storeOutput 56 4,
   outputImmediate 64 1, outputImmediate 72 0, outputImmediate 80 0, outputImmediate 88 0]

def success : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.jmp (.rel 4), 2⟩]

private def decodedAtOffset (pc : Nat) (ops : List Instr) : Prop :=
  (List.range ops.length).mapM (fun i =>
    Crypto.X86_64.FieldReplay.decodeAt decode instructions (pc + ((ops.take i).map Instr.len).sum)) = some ops

set_option maxRecDepth 16000 in
theorem control_decodes :
    decodedAtOffset 96 initializeConstants ∧ decodedAtOffset 614 [selectRoot 32 5] ∧
    decodedAtOffset 619 firstCheck ∧ decodedAtOffset 694 secondCheck ∧
    decodedAtOffset 798 [selectRoot 160 8] ∧ decodedAtOffset 819 nonzeroCheck ∧
    decodedAtOffset 841 negativeZero ∧ decodedAtOffset 850 parityCheck ∧
    decodedAtOffset 907 outputCoordinates ∧ decodedAtOffset 1027 success := by
  unfold decodedAtOffset
  decide +kernel


def fieldWord (s : Cpu) (offset : Val) : Val :=
  s.mem.readSize .q (s.regs.get .rsp + offset)

def wordsDiffer (s : Cpu) (a b : Val) : Val :=
  (((fieldWord s a ^^^ fieldWord s b) |||
    (fieldWord s (a + 8) ^^^ fieldWord s (b + 8))) |||
    (fieldWord s (a + 16) ^^^ fieldWord s (b + 16))) |||
    (fieldWord s (a + 24) ^^^ fieldWord s (b + 24))

def wordsNonzero (s : Cpu) (a : Val) : Val :=
  ((fieldWord s a ||| fieldWord s (a + 8)) ||| fieldWord s (a + 16)) ||| fieldWord s (a + 24)

private theorem branch_effect (s r : Cpu) (cond : Cc) (displacement : Val) (width : Nat) (front : Val)
    (check : Prop) [Decidable check] (flags : cond.eval r.flags = decide check)
    (target : canonical (s.rip + (front + BitVec.ofNat 64 width + displacement)) = true)
    (pc : r.rip = s.rip + front) (mem : r.mem = s.mem) (live : r.ms = none)
    (stack : r.regs.get .rsp = s.regs.get .rsp) (output : r.regs.get .rbx = s.regs.get .rbx)
    (sign : r.regs.get .rbp = s.regs.get .rbp) (root : r.regs.get .r12 = s.regs.get .r12) :
    let t := step ⟨.jcc cond displacement, width⟩ r
    t.rip = s.rip + (front + BitVec.ofNat 64 width + if check then displacement else 0) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 := by
  have okay : canonical (r.rip + BitVec.ofNat 64 width + displacement) = true := by
    rw [pc]
    simpa only [BitVec.add_assoc] using target
  have normalized : canonical (s.rip + (front + (BitVec.ofNat 64 width + displacement))) = true := by
    simpa only [BitVec.add_assoc] using target
  by_cases h : check <;> simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, flags,
     okay, normalized, h, pc, mem, stack, output, sign, root, BitVec.add_assoc]

set_option maxHeartbeats 2500000 in
theorem compareWords_effect (s : Cpu) (live : s.ms = none) (other : Val) :
    let t := run (compareWords other) s
    t.rip = s.rip + 73#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.flags.zf = decide (wordsDiffer s 224 other = 0#64) := by
  simp only [compareWords, loadStack, xorStack, orRegister, run, List.foldl_cons, List.foldl_nil]
  simp [stackOperand, step, Cpu.stopped, live, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.trunc_q, Value.writeView_q, Value.isZero,
    Regs.get_set_same, Regs.get_set_ne, Flags.fromResult, Flags.logic, Cpu.undefBit,
    Ea.addr, Ea.offset, Cpu.readMem, BitVec.add_assoc, wordsDiffer,
    fieldWord, wellFormed2, Operand.isMem]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, BitVec.or_eq_zero_iff,
    BitVec.xor_eq_zero_iff]

theorem firstCheck_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 187#64) = true) :
    let t := run firstCheck s
    t.rip = s.rip + (if wordsDiffer s 224 128 = 0#64 then 187#64 else 75#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 := by
  let r := run (compareWords 128) s
  obtain ⟨pc, mem, active, stack, output, sign, root, flags⟩ := compareWords_effect s live 128
  have endState := branch_effect s r .e 112 2 73#64 (wordsDiffer s 224 128 = 0#64)
    flags target pc mem active stack output sign root
  have final : run firstCheck s = step ⟨.jcc .e 112, 2⟩ r := by simp [firstCheck, run, r]
  simp only [final]
  have width : 75#64 + (if wordsDiffer s 224 128 = 0#64 then 112#64 else 0#64) =
      (if wordsDiffer s 224 128 = 0#64 then 187#64 else 75#64) := by split <;> rfl
  obtain ⟨rip, tail⟩ := endState
  exact ⟨rip.trans (congrArg (s.rip + ·) width), tail⟩

theorem secondCheck_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 337#64) = true) :
    let t := run secondCheck s
    t.rip = s.rip + (if wordsDiffer s 224 192 ≠ 0#64 then 337#64 else 79#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 := by
  let r := run (compareWords 192) s
  obtain ⟨pc, mem, active, stack, output, sign, root, flags⟩ := compareWords_effect s live 192
  have cond : Cc.ne.eval r.flags = decide (wordsDiffer s 224 192 ≠ 0#64) := by
    change Bool.not r.flags.zf = _
    rw [show r.flags.zf = _ from flags, decide_not]
  have endState := branch_effect s r .ne 258 6 73#64 (wordsDiffer s 224 192 ≠ 0#64)
    cond target pc mem active stack output sign root
  have final : run secondCheck s = step ⟨.jcc .ne 258, 6⟩ r := by simp [secondCheck, run, r]
  simp only [final]
  have width : 79#64 + (if wordsDiffer s 224 192 ≠ 0#64 then 258#64 else 0#64) =
      (if wordsDiffer s 224 192 ≠ 0#64 then 337#64 else 79#64) := by split <;> rfl
  obtain ⟨rip, tail⟩ := endState
  exact ⟨rip.trans (congrArg (s.rip + ·) width), tail⟩



theorem selectRoot_effect (s : Cpu) (live : s.ms = none) (offset : Val) (len : Nat) :
    let t := run [selectRoot offset len] s
    t.rip = s.rip + BitVec.ofNat 64 len ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .rsp + offset := by
  simp [selectRoot, run, step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Regs.get_set_same, Regs.get_set_ne, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q]

set_option maxHeartbeats 2000000 in
private theorem nonzeroPrefix_effect (s : Cpu) (live : s.ms = none) :
    let t := run (nonzeroCheck.take 4) s
    t.rip = s.rip + 20#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    Cc.ne.eval t.flags = decide (wordsNonzero s 96 ≠ 0#64) := by
  simp only [nonzeroCheck, List.take_succ_cons, List.take_zero, loadStack, stackOperand, run,
    List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setReg,
    Value.trunc_q, Value.writeView_q, Value.isZero, Regs.get_set_same, Regs.get_set_ne, Flags.fromResult,
    Flags.logic, Cpu.undefBit, Ea.addr, Ea.offset, BitVec.add_assoc, wordsNonzero, fieldWord, Cc.eval,
    wellFormed2, Operand.isMem]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.or_eq_zero_iff, and_assoc]

theorem nonzeroCheck_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 31#64) = true) :
    let t := run nonzeroCheck s
    t.rip = s.rip + (if wordsNonzero s 96 ≠ 0#64 then 31#64 else 22#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 := by
  let r := run (nonzeroCheck.take 4) s
  obtain ⟨pc, mem, active, stack, output, sign, root, flags⟩ := nonzeroPrefix_effect s live
  have endState := branch_effect s r .ne 9 2 20#64 (wordsNonzero s 96 ≠ 0#64)
    flags target pc mem active stack output sign root
  have final : run nonzeroCheck s = step ⟨.jcc .ne 9, 2⟩ r := rfl
  simp only [final]
  have width : 22#64 + (if wordsNonzero s 96 ≠ 0#64 then 9#64 else 0#64) =
      (if wordsNonzero s 96 ≠ 0#64 then 31#64 else 22#64) := by split <;> rfl
  obtain ⟨rip, tail⟩ := endState
  exact ⟨rip.trans (congrArg (s.rip + ·) width), tail⟩

theorem negativeZero_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 190#64) = true) :
    let t := run negativeZero s
    t.rip = s.rip + (if s.regs.get .rbp ≠ 0#64 then 190#64 else 9#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs = s.regs := by
  by_cases z : s.regs.get .rbp = 0#64 <;>
    simp [negativeZero, run, step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags,
      Cpu.getReg, Cpu.readOperand, Value.trunc_q, Value.isZero, Flags.fromResult, Flags.logic,
      Cc.eval, Cpu.undefBit, BitVec.add_assoc, target, z, wellFormed2, Operand.isMem]

private theorem parityFlag (x y : Val) :
    Value.isZero .q ((Value.writeView .d x (Value.trunc .d (Value.trunc .d x &&& Value.trunc .d 1#64))) - y) =
    decide ((x &&& 1#64) = y) := by
  have low : Value.writeView .d x (Value.trunc .d (Value.trunc .d x &&& Value.trunc .d 1#64)) = x &&& 1#64 := by
    simp only [Value.writeView, Value.trunc]
    bv_kernel
  rw [low]
  apply Bool.eq_iff_iff.mpr
  simp only [Value.isZero, Value.trunc_q, beq_iff_eq, decide_eq_true_eq]
  generalize x &&& 1#64 = low
  constructor <;> intro h <;> bv_omega

set_option maxHeartbeats 1500000 in
private theorem parityPrefix_effect (s : Cpu) (live : s.ms = none) :
    let t := run (parityCheck.take 3) s
    t.rip = s.rip + 11#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    Cc.e.eval t.flags = decide (fieldWord s 96 &&& 1#64 = s.regs.get .rbp) := by
  simp only [parityCheck, List.take_succ_cons, List.take_zero, loadStack, stackOperand, run,
    List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setReg,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, Flags.fromResult,
    Flags.logic, Flags.sub, Flags.subResult, Cpu.undefBit, Ea.addr, Ea.offset, BitVec.add_assoc,
    fieldWord, Cc.eval, wellFormed2, Operand.isMem, parityFlag]

theorem parityCheck_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 57#64) = true) :
    let t := run parityCheck s
    t.rip = s.rip + (if fieldWord s 96 &&& 1#64 = s.regs.get .rbp then 57#64 else 13#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 := by
  let r := run (parityCheck.take 3) s
  obtain ⟨pc, mem, active, stack, output, sign, root, flags⟩ := parityPrefix_effect s live
  have endState := branch_effect s r .e 44 2 11#64 (fieldWord s 96 &&& 1#64 = s.regs.get .rbp)
    flags target pc mem active stack output sign root
  have final : run parityCheck s = step ⟨.jcc .e 44, 2⟩ r := rfl
  simp only [final]
  have width : 13#64 + (if fieldWord s 96 &&& 1#64 = s.regs.get .rbp then 44#64 else 0#64) =
      (if fieldWord s 96 &&& 1#64 = s.regs.get .rbp then 57#64 else 13#64) := by split <;> rfl
  obtain ⟨rip, tail⟩ := endState
  exact ⟨rip.trans (congrArg (s.rip + ·) width), tail⟩


end Crypto.Ed25519.PointDecode.X86_64
