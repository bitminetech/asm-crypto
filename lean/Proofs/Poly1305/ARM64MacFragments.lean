import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Poly1305.ARM64CallSites
import Proofs.Poly1305.Composition

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)

def macMove (dst src : Arm64.Reg) := Arm64.Instr.logicalShift .W64 .ORR dst .xzr src .LSL 0
def macAdd (dst lhs rhs : Arm64.Reg) := Arm64.Instr.addSubShift .W64 .ADD dst lhs rhs .LSL 0
def macMaskFull (dst : Arm64.Reg) := Arm64.Instr.logicalImm .W64 .AND dst .x22 (-16#64)

def macHeader : List Arm64.Instr :=
  [macMove .x19 .x0, readWord .x9 .x1 8#64, macAdd .x20 .x1 .x9, readWord .x22 .x1 16#64,
   macMove .x21 .x2, addImm .x1 .sp 0, macMove .x0 .x19]

def macControl (sp : Word) : Word := sp + 80#64

def macControlArgs (pad : Arm64.Reg) : List Arm64.Instr :=
  [addImm .x9 .sp 80, .stp .W64 .x2 pad (.Offset .x9 0#64), macMove .x2 .x9]

def macFullArgs : List Arm64.Instr :=
  [addImm .x0 .sp 0, macMove .x1 .x20, macMaskFull .x2, setReg .x3 1] ++ macControlArgs .x3

def macTailGuard : List Arm64.Instr := [.logicalImm .W64 .ANDS .x9 .x22 15#64, .bCond .EQ 80#64]

def macTailSetup : List Arm64.Instr :=
  [.stp .W64 .xzr .xzr (.Offset .sp 64#64), macMaskFull .x10, macAdd .x10 .x20 .x10,
   addImm .x13 .sp 64, setReg .x11 0]

def macTailCopy : List Arm64.Instr :=
  [.ldr .W32 .B8 false .x12 (.RegOffset .x10 .x11 .UXTX 0),
   .str .B8 .x12 (.RegOffset .x13 .x11 .UXTX 0), addImm .x11 .x11 1,
   .addSubShift .W64 .SUBS .xzr .x11 .x9 .LSL 0, .bCond .CC (-16#64)]

def macTailArgs : List Arm64.Instr :=
  [.moveWide .W32 .MOVZ .x12 1 0, .str .B8 .x12 (.RegOffset .x13 .x9 .UXTX 0),
   addImm .x0 .sp 0, macMove .x1 .x13, setReg .x2 16] ++ macControlArgs .xzr

def macEmitArgs : List Arm64.Instr := [addImm .x0 .sp 0, macMove .x1 .x21]

theorem mac_fragments :
    ((macInstructions.drop 8).take 7).mapM Crypto.Keccak256.ARM64.decodeChunk = some macHeader ∧
    ((macInstructions.drop 16).take 7).mapM Crypto.Keccak256.ARM64.decodeChunk = some macFullArgs ∧
    ((macInstructions.drop 24).take 2).mapM Crypto.Keccak256.ARM64.decodeChunk = some macTailGuard ∧
    ((macInstructions.drop 26).take 5).mapM Crypto.Keccak256.ARM64.decodeChunk = some macTailSetup ∧
    ((macInstructions.drop 31).take 5).mapM Crypto.Keccak256.ARM64.decodeChunk = some macTailCopy ∧
    ((macInstructions.drop 36).take 8).mapM Crypto.Keccak256.ARM64.decodeChunk = some macTailArgs ∧
    ((macInstructions.drop 45).take 2).mapM Crypto.Keccak256.ARM64.decodeChunk = some macEmitArgs := by decide +kernel

private theorem divide_count (n : Word) :
    (n &&& (-16#64)).toNat = n.toNat / 16 * 16 := by
  have mask : n &&& (-16#64) = n >>> (4 : Nat) <<< (4 : Nat) := by bv_kernel
  rw [mask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.isLt)

private theorem remaining_count (n : Word) : (n &&& 15#64).toNat = n.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod n.toNat 4

@[local simp] private theorem sp_flags (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).sp = s.sp := by cases s; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem mac_header_effect (s : Arm64.State)
    (offset : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true) :
    let out := runDecoded macHeader s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x21 = s.readReg64 .x2 ∧
      out.readReg64 .x20 = s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64) ∧
      out.readReg64 .x22 = s.mem.read64 (s.readReg64 .x1 + 16#64) ∧
      out.readReg64 .x1 = s.sp ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.pc = s.pc + 28#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [macHeader, macMove, macAdd, readWord, addImm, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.execLdr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.Memory.readSized, Arm64.shiftVal, Arm64.shift64, addWithCarry64_add,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, offset, count, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
theorem mac_full_args_effect (s : Arm64.State)
    (low : s.mem.canWrite (macControl s.sp) 8 = true)
    (high : s.mem.canWrite (macControl s.sp + 8#64) 8 = true) :
    let out := runDecoded macFullArgs s
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = s.readReg64 .x20 ∧
      out.readReg64 .x2 = macControl s.sp ∧
      out.mem = writeWords s.mem (macControl s.sp) (fun i => if i = 0 then s.readReg64 .x22 &&& (-16#64) else 1#64) 2 ∧
      out.sp = s.sp ∧ out.pc = s.pc + 28#64 ∧ out.status = s.status ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  simp only [macControl, BitVec.add_assoc, show (80#64 + 8#64 : Word) = 88#64 by decide] at low high
  simp (config := {decide := true}) [macFullArgs, macControlArgs, macControl, addImm, macMove, macMaskFull,
    setReg, writeWords, runDecoded, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.execLogicalImm,
    Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.evalAddSub, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x0,
    Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x9, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    addWithCarry64_add, low, high, BitVec.add_assoc]

theorem mac_count_rounded (n : Word) : (n &&& (-16#64)).toNat = n.toNat / 16 * 16 :=
  divide_count n

set_option maxHeartbeats 4400000 in
theorem mac_tail_guard_effect (s : Arm64.State) :
    let out := runDecoded macTailGuard s
    let rest := (s.readReg64 .x22).toNat % 16
    (out.readReg64 .x9).toNat = rest ∧ out.pc = s.pc + (if rest = 0 then 84#64 else 8#64) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  have remainder := remaining_count (s.readReg64 .x22)
  have zero : ((s.readReg64 .x22 &&& 15#64) == 0#64) = decide ((s.readReg64 .x22).toNat % 16 = 0) := by
    rw [beq_eq_decide]
    have eq : ((s.readReg64 .x22 &&& 15#64) = 0#64) ↔ (s.readReg64 .x22).toNat % 16 = 0 := by
      simp only [← BitVec.toNat_inj, remainder, BitVec.toNat_ofNat, Nat.zero_mod]
    simp [eq]
  simp (config := {decide := true}) [macTailGuard, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x9, Arm64.Reg.x22, BitVec.add_assoc, remainder, zero]
  all_goals split <;> simp_all [BitVec.add_assoc]

end Crypto.Poly1305.ARM64
