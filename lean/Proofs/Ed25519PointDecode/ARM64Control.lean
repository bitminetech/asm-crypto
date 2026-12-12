import Proofs.Ed25519PointDecode.ARM64Entry
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (runDecoded)

def initializeField (offset : Nat) (value : BitVec 16) : List Instr :=
  [.addSubImm .W64 .ADD .x13 .x15 (BitVec.ofNat 12 offset) false,
   .moveWide .W64 .MOVZ .x9 value 0,
   .stp .W64 .x9 .xzr (.Offset .x13 0),
   .stp .W64 .xzr .xzr (.Offset .x13 16)]

def initializeConstants : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 0 false] ++ initializeField 288 0 ++ initializeField 320 1

def selectRoot (offset : Nat) : Instr := .addSubImm .W64 .ADD .x21 .sp (BitVec.ofNat 12 offset) false

def loadPair (lo hi : Reg) (offset : Nat) : Instr :=
  .ldp .W64 false lo hi (.Offset .sp (BitVec.ofNat 64 offset))

def reduceFour : List Instr :=
  [.logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x11 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 0 false]

def compareFields (other : Nat) (condition : CondCode) (target : BitVec 64) : List Instr :=
  [loadPair .x9 .x10 224, loadPair .x11 .x12 240, loadPair .x15 .x16 other,
   .logicalShift .W64 .EOR .x9 .x9 .x15 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x16 .LSL 0,
   loadPair .x15 .x16 (other + 16),
   .logicalShift .W64 .EOR .x11 .x11 .x15 .LSL 0,
   .logicalShift .W64 .EOR .x12 .x12 .x16 .LSL 0] ++
   reduceFour ++ [.bCond condition target]

def firstCheck : List Instr := compareFields 128 .EQ 76
def secondCheck : List Instr := compareFields 192 .NE 204

def nonzeroCheck : List Instr :=
  [loadPair .x9 .x10 96, loadPair .x11 .x12 112] ++ reduceFour ++ [.bCond .NE 8]

def negativeZero : Instr := .cbz .W64 true .x20 140

def parityCheck : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 96),
   .logicalImm .W64 .AND .x9 .x9 1,
   .addSubShift .W64 .SUBS .xzr .x9 .x20 .LSL 0,
   .bCond .EQ 32]

def copyCoordinate (source destination : Nat) : List Instr :=
  [.addSubImm .W64 .ADD .x13 .x15 (BitVec.ofNat 12 source) false,
   .addSubImm .W64 .ADD .x14 .x19 (BitVec.ofNat 12 destination) false,
   .ldp .W64 false .x9 .x10 (.Offset .x13 0),
   .ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0),
   .stp .W64 .x11 .x12 (.Offset .x14 16)]

def outputCoordinates : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 0 false] ++ copyCoordinate 96 0 ++ copyCoordinate 0 32 ++
    [.addSubImm .W64 .ADD .x13 .x19 64 false,
     .moveWide .W64 .MOVZ .x9 1 0,
     .stp .W64 .x9 .xzr (.Offset .x13 0),
     .stp .W64 .xzr .xzr (.Offset .x13 16)]

def success : List Instr := [.moveWide .W64 .MOVZ .x0 0 0, .b 8]

private def decodedAt (offset : Nat) (ops : List Instr) : Prop :=
  ((List.range ops.length).mapM fun i => decodeAt program (offset + 4 * i)) = some ops

set_option maxRecDepth 16000 in
theorem control_decodes :
    decodedAt 92 initializeConstants ∧ decodedAt 404 [selectRoot 32] ∧
    decodedAt 408 firstCheck ∧ decodedAt 460 secondCheck ∧ decodedAt 528 [selectRoot 160] ∧
    decodedAt 544 nonzeroCheck ∧ decodedAt 572 [negativeZero] ∧ decodedAt 576 parityCheck ∧
    decodedAt 620 outputCoordinates ∧ decodedAt 704 success := by
  unfold decodedAt
  decide +kernel

open Crypto.ARM64.Imported (addWithCarry64_add)

def fieldWord (s : State) (offset : Nat) : BitVec 64 :=
  s.mem.read64 (s.sp + BitVec.ofNat 64 offset)

def fieldReadable (s : State) (offset : Nat) : Prop :=
  ∀ i : Fin 4, s.mem.canRead (s.sp + BitVec.ofNat 64 (offset + 8 * i.val)) 8 = true

def fieldXor (s : State) (a b : Nat) : BitVec 64 :=
  ((fieldWord s a ^^^ fieldWord s b) ||| (fieldWord s (a + 8) ^^^ fieldWord s (b + 8))) |||
  ((fieldWord s (a + 16) ^^^ fieldWord s (b + 16)) |||
    (fieldWord s (a + 24) ^^^ fieldWord s (b + 24)))

theorem fieldXor_zero (s : State) (a b : Nat) :
    fieldXor s a b = 0#64 ↔ ∀ i : Fin 4,
      fieldWord s (a + 8 * i.val) = fieldWord s (b + 8 * i.val) := by
  unfold fieldXor
  constructor
  · intro h i
    fin_cases i <;> simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero] <;> bv_kernel
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp at h0 h1 h2 h3
    bv_kernel

private theorem cmpZero (w : BitVec 64) : ConditionHolds .EQ
    (AddWithCarry64 w (~~~0#64) true).2 = decide (w = 0#64) := by
  simp only [ConditionHolds, AddWithCarry64]
  bv_kernel

private theorem cmpNonzero (w : BitVec 64) : ConditionHolds .NE
    (AddWithCarry64 w (~~~0#64) true).2 = decide (w ≠ 0#64) := by
  simp only [ConditionHolds, AddWithCarry64]
  bv_kernel

theorem compareFields_prefix (s : State) (other : Nat) (cond : CondCode) (target : BitVec 64)
    (aligned : s.spAligned = true) (left : fieldReadable s 224) (right : fieldReadable s other) :
    let r := runDecoded ((compareFields other cond target).take 12) s
    r.pc = s.pc + 48#64 ∧ r.mem = s.mem ∧ r.sp = s.sp ∧ r.status = s.status ∧
    r.readReg64 .x19 = s.readReg64 .x19 ∧ r.readReg64 .x20 = s.readReg64 .x20 ∧
    r.readReg64 .x21 = s.readReg64 .x21 ∧
    r.pstate = (AddWithCarry64 (fieldXor s 224 other) (~~~0#64) true).2 := by
  have a0 := left 0
  have a1 := left 1
  have a2 := left 2
  have a3 := left 3
  have b0 := right 0
  have b1 := right 1
  have b2 := right 2
  have b3 := right 3
  change s.mem.canRead (s.sp + 224#64) 8 = true at a0
  change s.mem.canRead (s.sp + 232#64) 8 = true at a1
  change s.mem.canRead (s.sp + 240#64) 8 = true at a2
  change s.mem.canRead (s.sp + 248#64) 8 = true at a3
  change s.mem.canRead (s.sp + BitVec.ofNat 64 other) 8 = true at b0
  rw [show other + 8 * (1 : Fin 4).val = other + 8 by rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at b1
  rw [show other + 8 * (2 : Fin 4).val = other + 16 by rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at b2
  rw [show other + 8 * (3 : Fin 4).val = other + 24 by rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at b3
  simp only [BitVec.add_assoc] at b1 b2 b3
  have alignment : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  simp (config := {decide := true}) [compareFields, loadPair, reduceFour, fieldWord, fieldXor,
    runDecoded, execInstWithSvc, execLdp, execLogicalShift, execAddSubImm, evalLogical, evalAddSub,
    shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x15,
    Reg.x16, Reg.x19, Reg.x20, Reg.x21, BitVec.ofNat_add, BitVec.add_assoc, State.spAligned, alignment,
    a0, a1, a2, a3, b0, b1, b2, b3]




private theorem checkBranch (s r : State) (cond : CondCode) (target : BitVec 64) (check : Prop) (width : BitVec 64)
    [Decidable check] (flags : ConditionHolds cond r.pstate = decide check)
    (pc : r.pc = s.pc + width) (mem : r.mem = s.mem) (sp : r.sp = s.sp)
    (status : r.status = s.status)
    (output : r.readReg64 .x19 = s.readReg64 .x19)
    (sign : r.readReg64 .x20 = s.readReg64 .x20)
    (selected : r.readReg64 .x21 = s.readReg64 .x21) :
    let t := runDecoded [.bCond cond target] r
    t.pc = s.pc + (if check then width + target else width + 4#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 := by
  change (execInstWithSvc noSyscalls (.bCond cond target) r).pc = _ ∧
    (execInstWithSvc noSyscalls (.bCond cond target) r).mem = _ ∧
    (execInstWithSvc noSyscalls (.bCond cond target) r).sp = _ ∧
    (execInstWithSvc noSyscalls (.bCond cond target) r).status = _ ∧
    (execInstWithSvc noSyscalls (.bCond cond target) r).readReg64 .x19 = _ ∧
    (execInstWithSvc noSyscalls (.bCond cond target) r).readReg64 .x20 = _ ∧
    (execInstWithSvc noSyscalls (.bCond cond target) r).readReg64 .x21 = _
  rw [show execInstWithSvc noSyscalls (.bCond cond target) r =
    if check then r.setPC (r.pc + target) else r.advancePC from by
      simp only [execInstWithSvc, flags, decide_eq_true_eq]]
  split <;> exact ⟨by simp [State.setPC, State.advancePC, pc, BitVec.add_assoc],
    mem, sp, status, output, sign, selected⟩

theorem firstCheck_effect (s : State) (aligned : s.spAligned = true)
    (left : fieldReadable s 224) (right : fieldReadable s 128) :
    let t := runDecoded firstCheck s
    t.pc = s.pc + (if fieldXor s 224 128 = 0#64 then 124#64 else 52#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 := by
  let ops := (compareFields 128 .EQ 76#64).take 12
  have shape : firstCheck = ops ++ [.bCond .EQ 76#64] := rfl
  simp only [shape, Crypto.Poly1305.ARM64.run_append]
  obtain ⟨pc, mem, sp, status, output, sign, selected, flags⟩ :=
    compareFields_prefix s 128 .EQ 76#64 aligned left right
  exact checkBranch s (runDecoded ops s) .EQ 76#64 _ 48#64 (flags ▸ cmpZero _) pc mem sp status
    output sign selected

theorem secondCheck_effect (s : State) (aligned : s.spAligned = true)
    (left : fieldReadable s 224) (right : fieldReadable s 192) :
    let t := runDecoded secondCheck s
    t.pc = s.pc + (if fieldXor s 224 192 ≠ 0#64 then 252#64 else 52#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 := by
  let ops := (compareFields 192 .NE 204#64).take 12
  have shape : secondCheck = ops ++ [.bCond .NE 204#64] := rfl
  simp only [shape, Crypto.Poly1305.ARM64.run_append]
  obtain ⟨pc, mem, sp, status, output, sign, selected, flags⟩ :=
    compareFields_prefix s 192 .NE 204#64 aligned left right
  exact checkBranch s (runDecoded ops s) .NE 204#64 _ 48#64 (flags ▸ cmpNonzero _) pc mem sp status
    output sign selected



def fieldOr (s : State) (a : Nat) : BitVec 64 :=
  (fieldWord s a ||| fieldWord s (a + 8)) ||| (fieldWord s (a + 16) ||| fieldWord s (a + 24))

theorem fieldOr_zero (s : State) (a : Nat) :
    fieldOr s a = 0#64 ↔ ∀ i : Fin 4, fieldWord s (a + 8 * i.val) = 0#64 := by
  unfold fieldOr
  constructor
  · intro h i
    fin_cases i <;> simp only [Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.add_zero] <;> bv_kernel
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp at h0 h1 h2 h3
    bv_kernel

theorem selectRoot_effect (s : State) (offset : Nat) (small : offset < 4096) :
    let t := runDecoded [selectRoot offset] s
    t.pc = s.pc + 4#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.sp + BitVec.ofNat 64 offset := by
  have extend : (BitVec.ofNat 12 offset).zeroExtend 64 = BitVec.ofNat 64 offset := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt small]
  simp (config := {decide := true}) [selectRoot, runDecoded, execInstWithSvc, execAddSubImm,
    evalAddSub, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21, addWithCarry64_add, extend]

theorem negativeZero_effect (s : State) :
    let t := runDecoded [negativeZero] s
    t.pc = s.pc + (if s.readReg64 .x20 ≠ 0#64 then 140#64 else 4#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.regs = s.regs := by
  change (execInstWithSvc noSyscalls negativeZero s).pc = _ ∧
    (execInstWithSvc noSyscalls negativeZero s).mem = _ ∧
    (execInstWithSvc noSyscalls negativeZero s).sp = _ ∧
    (execInstWithSvc noSyscalls negativeZero s).status = _ ∧
    (execInstWithSvc noSyscalls negativeZero s).regs = _
  simp (config := {decide := true}) only [negativeZero, execInstWithSvc, State.readReg64,
    State.readReg, Reg.x20, Bool.false_eq_true, if_false, Bool.bne_true, Bool.not_eq_true,
    beq_eq_false_iff_ne]
  by_cases sign : s.regs.read 20#5 = 0#64 <;> simp [sign, State.advancePC, State.setPC]


theorem nonzeroCheck_prefix (s : State) (aligned : s.spAligned = true)
    (readable : fieldReadable s 96) :
    let r := runDecoded (nonzeroCheck.take 6) s
    r.pc = s.pc + 24#64 ∧ r.mem = s.mem ∧ r.sp = s.sp ∧ r.status = s.status ∧
    r.readReg64 .x19 = s.readReg64 .x19 ∧ r.readReg64 .x20 = s.readReg64 .x20 ∧
    r.readReg64 .x21 = s.readReg64 .x21 ∧
    r.pstate = (AddWithCarry64 (fieldOr s 96) (~~~0#64) true).2 := by
  have a0 := readable 0
  have a1 := readable 1
  have a2 := readable 2
  have a3 := readable 3
  change s.mem.canRead (s.sp + 96#64) 8 = true at a0
  change s.mem.canRead (s.sp + 104#64) 8 = true at a1
  change s.mem.canRead (s.sp + 112#64) 8 = true at a2
  change s.mem.canRead (s.sp + 120#64) 8 = true at a3
  have alignment : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  simp (config := {decide := true}) [nonzeroCheck, loadPair, reduceFour, fieldWord, fieldOr,
    runDecoded, execInstWithSvc, execLdp, execLogicalShift, execAddSubImm, evalLogical, evalAddSub,
    shiftVal, shift64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    Reg.x19, Reg.x20, Reg.x21, BitVec.add_assoc, State.spAligned, alignment, a0, a1, a2, a3]

private theorem signFlag (w sign : BitVec 64) : ConditionHolds .EQ
    (AddWithCarry64 (w &&& 1#64) (~~~sign) true).2 = decide ((w &&& 1#64) = sign) := by
  change ((AddWithCarry64 (w &&& 1#64) (~~~sign) true).1 == 0#64) = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  generalize w &&& 1#64 = low
  constructor <;> intro h <;> bv_omega


theorem parityCheck_prefix (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 96#64) 8 = true) :
    let r := runDecoded (parityCheck.take 3) s
    r.pc = s.pc + 12#64 ∧ r.mem = s.mem ∧ r.sp = s.sp ∧ r.status = s.status ∧
    r.readReg64 .x19 = s.readReg64 .x19 ∧ r.readReg64 .x20 = s.readReg64 .x20 ∧
    r.readReg64 .x21 = s.readReg64 .x21 ∧
    r.pstate = (AddWithCarry64 (fieldWord s 96 &&& 1#64) (~~~s.readReg64 .x20) true).2 := by
  have alignment : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  simp (config := {decide := true}) [parityCheck, fieldWord, runDecoded, execInstWithSvc, execLdr,
    execLogicalImm, execAddSubShift, evalLogical, evalAddSub, shiftVal, shift64, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.readSized,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPState,
    RegFile.read, RegFile.write, Reg.x9, Reg.x19, Reg.x20, Reg.x21, BitVec.add_assoc, State.spAligned,
    alignment, readable]

theorem nonzeroCheck_effect (s : State) (aligned : s.spAligned = true) (readable : fieldReadable s 96) :
    let t := runDecoded nonzeroCheck s
    t.pc = s.pc + (if fieldOr s 96 ≠ 0#64 then 32#64 else 28#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 := by
  let ops := nonzeroCheck.take 6
  have shape : nonzeroCheck = ops ++ [.bCond .NE 8#64] := rfl
  simp only [shape, Crypto.Poly1305.ARM64.run_append]
  obtain ⟨pc, mem, sp, status, output, sign, selected, flags⟩ := nonzeroCheck_prefix s aligned readable
  exact checkBranch s (runDecoded ops s) .NE 8#64 _ 24#64 (flags ▸ cmpNonzero _) pc mem sp status
    output sign selected

theorem parityCheck_effect (s : State) (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.sp + 96#64) 8 = true) :
    let t := runDecoded parityCheck s
    t.pc = s.pc + (if fieldWord s 96 &&& 1#64 = s.readReg64 .x20 then 44#64 else 16#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 := by
  let ops := parityCheck.take 3
  have shape : parityCheck = ops ++ [.bCond .EQ 32#64] := rfl
  simp only [shape, Crypto.Poly1305.ARM64.run_append]
  obtain ⟨pc, mem, sp, status, output, sign, selected, flags⟩ := parityCheck_prefix s aligned readable
  exact checkBranch s (runDecoded ops s) .EQ 32#64 _ 12#64 (flags ▸ signFlag _ _) pc mem sp status
    output sign selected


end Crypto.Ed25519.PointDecode.ARM64
