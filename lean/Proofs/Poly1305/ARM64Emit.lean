import Proofs.Poly1305.ARM64Init
import Proofs.Poly1305.Emit

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

structure EmitMemory (s : Arm64.State) : Prop where
  h0 : s.mem.canRead (s.readReg64 .x0) 8 = true
  h1 : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  h2 : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true
  s0 : s.mem.canRead (s.readReg64 .x0 + 48#64) 8 = true
  s1 : s.mem.canRead (s.readReg64 .x0 + 56#64) 8 = true
  tagLo : s.mem.canWrite (s.readReg64 .x1) 8 = true
  tagHi : s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true

def emitLoad : List Arm64.Instr :=
  [.ldp .W64 false .x2 .x3 (.Offset .x0 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 16)]

def emitReduce : List Arm64.Instr :=
  [.addSubImm .W64 .ADDS .x5 .x2 5 false,
   .addSubCarry .W64 .ADDS .x6 .x3 .xzr,
   .addSubCarry .W64 .ADD .x7 .x4 .xzr,
   .logicalImm .W64 .ANDS .xzr .x7 0xfffffffffffffffc#64,
   .condSelect .W64 .CSEL .x2 .x5 .x2 .NE,
   .condSelect .W64 .CSEL .x3 .x6 .x3 .NE]

def emitStores : List Arm64.Instr :=
  [.ldp .W64 false .x5 .x6 (.Offset .x0 48),
   .addSubShift .W64 .ADDS .x2 .x2 .x5 .LSL 0,
   .addSubCarry .W64 .ADD .x3 .x3 .x6,
   .stp .W64 .x2 .x3 (.Offset .x1 0)]

def emitStatus : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0 0

def emitWrite : List Arm64.Instr := emitStores ++ [emitStatus, .ret .lr]

def emitProgram : List Arm64.Instr := emitLoad ++ emitReduce ++ emitWrite

theorem emit_program_decoded :
    emitInstructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some emitProgram := by
  decide +kernel

theorem addWithCarry64_word (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a b carry).1 = (addWord a b carry).1 ∧
    (Arm64.AddWithCarry64 a b carry).2.c = (addWord a b carry).2 := by
  let cin : BitVec 65 := if carry then 1#65 else 0#65
  let wide := cin + (b.zeroExtend 65 + a.zeroExtend 65)
  have values : wide.toNat = a.toNat + b.toNat + carry.toNat := by
    have fitA := a.isLt
    have fitB := b.isLt
    have fitC : carry.toNat ≤ 1 := by cases carry <;> decide
    have cv : cin.toNat = carry.toNat := by cases carry <;> decide
    have av : (a.zeroExtend 65).toNat = a.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have bv : (b.zeroExtend 65).toNat = b.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    unfold wide
    rw [BitVec.toNat_add, BitVec.toNat_add, av, bv, cv,
      Nat.mod_eq_of_lt (by omega : b.toNat + a.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : carry.toNat + (b.toNat + a.toNat) < 2 ^ 65)]
    omega
  change (wide.truncate 64 = (addWord a b carry).1) ∧ (wide.msb = (addWord a b carry).2)
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, values, addWord]
  · simp [BitVec.msb_eq_decide, values, addWord, radix]

theorem clear_low_bits_test (w : Word) :
    (!((w &&& 0xfffffffffffffffc#64) == 0#64)) = decide (4 ≤ w.toNat) := by
  have bits : (w &&& 0xfffffffffffffffc#64) = (w >>> (2 : Nat)) <<< (2 : Nat) := by bv_kernel
  have fit := w.isLt
  have value : (w &&& 0xfffffffffffffffc#64).toNat = w.toNat / 4 * 4 := by
    rw [bits, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    omega
  have isZero : (w &&& 0xfffffffffffffffc#64) = 0#64 ↔ w.toNat < 4 := by
    rw [← BitVec.toNat_inj, value]
    change w.toNat / 4 * 4 = 0 ↔ w.toNat < 4
    omega
  by_cases low : w.toNat < 4
  · simp [(isZero.mpr low), Nat.not_le.mpr low]
  · simp [show (w &&& 0xfffffffffffffffc#64) ≠ 0#64 from fun h => low (isZero.mp h), Nat.le_of_not_gt low]

theorem word_add_result (a b : Word) (carry : Bool) :
    (addWord a b carry).1 = (a + b) + BitVec.ofNat 64 carry.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [addWord, BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]

def reducedLimbs (lo mid hi : Word) : Word × Word :=
  let g0 := addWord lo 5#64 false
  let g1 := addWord mid 0#64 g0.2
  let g2 := hi + BitVec.ofNat 64 g1.2.toNat
  if 4 ≤ g2.toNat then (g0.1, g1.1) else (lo, mid)

private theorem pstate_gpr (s : Arm64.State) (r : BitVec 5) (v : Word) :
    (s.writeReg64 (.gpr r) v).pstate = s.pstate := by
  cases s
  simp [Arm64.State.writeReg64]

private theorem sp_pstate (s : Arm64.State) (p : Arm64.PState) : (s.setPState p).sp = s.sp := by
  cases s
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9500000 in
theorem emit_reduce (s : Arm64.State) :
    let out := runDecoded emitReduce s
    let reduced := reducedLimbs (s.readReg64 .x2) (s.readReg64 .x3) (s.readReg64 .x4)
    out.readReg64 .x2 = reduced.1 ∧ out.readReg64 .x3 = reduced.2 ∧
    out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
    out.readReg64 .lr = s.readReg64 .lr ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
    out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  have addResult (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carryResult (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  have top (a : Word) (c : Bool) : (addWord a 0#64 c).1 = a + BitVec.ofNat 64 c.toNat := by
    rw [word_add_result, BitVec.add_zero]
  simp (config := {decide := true}) [emitReduce, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.execCondSelect, Arm64.ConditionHolds,
    Arm64.evalAddSub, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.lr, reducedLimbs, addResult, carryResult,
    top, clear_low_bits_test, BitVec.add_assoc, pstate_gpr, sp_pstate]
  split <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem emit_load (s : Arm64.State) (entry : EmitMemory s) :
    let out := runDecoded emitLoad s
    let p := s.readReg64 .x0
    out.readReg64 .x2 = s.mem.read64 p ∧ out.readReg64 .x3 = s.mem.read64 (p + 8#64) ∧
    out.readReg64 .x4 = s.mem.read64 (p + 16#64) ∧ out.mem = s.mem ∧
    out.readReg64 .x0 = p ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
    out.readReg64 .lr = s.readReg64 .lr ∧ out.status = s.status := by
  obtain ⟨lo, mid, hi, _, _, _, _⟩ := entry
  simp (config := {decide := true}) [emitLoad, runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execLdr,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.lr, lo, mid, hi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem emit_write (s : Arm64.State)
    (s0 : s.mem.canRead (s.readReg64 .x0 + 48#64) 8 = true)
    (s1 : s.mem.canRead (s.readReg64 .x0 + 56#64) 8 = true)
    (tagLo : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (tagHi : s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true) :
    let p := s.readReg64 .x0
    let tag := s.readReg64 .x1
    let data := addPair (s.readReg64 .x2, s.readReg64 .x3)
      (s.mem.read64 (p + 48#64), s.mem.read64 (p + 56#64))
    let out := runDecoded emitWrite s
    out.mem = (s.mem.write64 tag data.1).write64 (tag + 8#64) data.2 ∧
      out.pc = s.readReg64 .lr ∧ out.status = s.status := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [emitWrite, emitStores, emitStatus, Arm64.execMoveWide, runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal,
    Arm64.shift64, Arm64.evalAddSub, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x5,
    Arm64.Reg.x6, Arm64.Reg.lr, addPair, result, carry, s0, s1, tagLo, tagHi, BitVec.add_assoc]

def emitTag (s : Arm64.State) : Word × Word :=
  let p := s.readReg64 .x0
  emitLimbs (s.mem.read64 p) (s.mem.read64 (p + 8#64)) (s.mem.read64 (p + 16#64))
    (s.mem.read64 (p + 48#64)) (s.mem.read64 (p + 56#64))

theorem emit_execute (s : Arm64.State) (entry : EmitMemory s) :
    let out := runDecoded emitProgram s
    let tag := s.readReg64 .x1
    out.mem = (s.mem.write64 tag (emitTag s).1).write64 (tag + 8#64) (emitTag s).2 ∧
      out.pc = s.readReg64 .lr ∧ out.status = s.status := by
  let loaded := runDecoded emitLoad s
  let reduced := runDecoded emitReduce loaded
  obtain ⟨h0, h1, h2, loadMem, loadP, loadTag, loadLink, loadStatus⟩ := emit_load s entry
  obtain ⟨r0, r1, stateP, tagP, link, memory, _, _, status⟩ := emit_reduce loaded
  have m : reduced.mem = s.mem := memory.trans loadMem
  have p : reduced.readReg64 .x0 = s.readReg64 .x0 := stateP.trans loadP
  have t : reduced.readReg64 .x1 = s.readReg64 .x1 := tagP.trans loadTag
  have ret : reduced.readReg64 .lr = s.readReg64 .lr := link.trans loadLink
  have live : reduced.status = s.status := status.trans loadStatus
  have first : reduced.mem.canRead (reduced.readReg64 .x0 + 48#64) 8 = true := by rw [m, p]; exact entry.s0
  have second : reduced.mem.canRead (reduced.readReg64 .x0 + 56#64) 8 = true := by rw [m, p]; exact entry.s1
  have tagLo : reduced.mem.canWrite (reduced.readReg64 .x1) 8 = true := by rw [m, t]; exact entry.tagLo
  have tagHi : reduced.mem.canWrite (reduced.readReg64 .x1 + 8#64) 8 = true := by rw [m, t]; exact entry.tagHi
  have effect := emit_write reduced first second tagLo tagHi
  dsimp only at effect
  change reduced.readReg64 .x2 = _ at r0
  change reduced.readReg64 .x3 = _ at r1
  change loaded.readReg64 .x2 = _ at h0
  change loaded.readReg64 .x3 = _ at h1
  change loaded.readReg64 .x4 = _ at h2
  rw [m, p, t, ret, live, r0, r1, h0, h1, h2] at effect
  simp only [emitProgram, run_append]
  simpa [emitTag, emitLimbs, reducedLimbs, Prod.eta] using effect

theorem emit_status (s : Arm64.State) : (runDecoded emitProgram s).readReg64 .x0 = 0#64 := by
  rw [emitProgram, emitWrite, run_append, run_append, run_append]
  let before := runDecoded emitStores (runDecoded emitReduce (runDecoded emitLoad s))
  change (runDecoded [emitStatus, .ret .lr] before).readReg64 .x0 = 0#64
  simp [emitStatus, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.lr]

end Crypto.Poly1305.ARM64
