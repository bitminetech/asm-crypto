import Proofs.HKDFSHA256.RISCV64ExpandFrame
import Proofs.HMACSHA256.RISCV64Pad

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64
open scoped Crypto.HMACSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64 (routineAddress decodeRange runOps runOpsEvents ProgramExecution
  RoutineGrant RangeReady linked_ready_range_executes localBodies routine_readonly_of_exec
  padCode padWord finish setPC setPC_reg setPC_mem)

private abbrev Op := Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

def loopCode : List Op := [.scalar ⟨.branch .geu 24 21 248, 4⟩]
def tagCode : List Op := [
  .scalar ⟨.addi 5 19 128, 4⟩, .scalar ⟨.add 5 5 23, 2⟩,
  .scalar ⟨.store .byte 22 5 0, 4⟩, .scalar ⟨.addi 6 0 1, 2⟩,
  .scalar ⟨.branch .ne 22 6 26, 4⟩]
def firstHeaderCode : List Op := [
  .scalar ⟨.addi 5 0 56, 4⟩, .scalar ⟨.store .double 5 19 16, 4⟩,
  .scalar ⟨.addi 5 23 65, 4⟩, .scalar ⟨.store .double 5 19 24, 4⟩,
  .scalar ⟨.addi 29 19 64, 4⟩, .scalar ⟨.jump 44, 2⟩]
def laterHeaderCode : List Op := [
  .scalar ⟨.addi 5 0 24, 2⟩, .scalar ⟨.store .double 5 19 16, 4⟩,
  .scalar ⟨.addi 5 23 97, 4⟩, .scalar ⟨.store .double 5 19 24, 4⟩]

def previousCode : List Op := [
  .scalar ⟨.load .double 5 2 64, 2⟩, .scalar ⟨.store .double 5 19 96, 4⟩,
  .scalar ⟨.load .double 5 2 72, 2⟩, .scalar ⟨.store .double 5 19 104, 4⟩,
  .scalar ⟨.load .double 5 2 80, 2⟩, .scalar ⟨.store .double 5 19 112, 4⟩,
  .scalar ⟨.load .double 5 2 88, 2⟩, .scalar ⟨.store .double 5 19 120, 4⟩,
  .scalar ⟨.addi 29 19 32, 4⟩]
def expandPadCode : List Op := padCode 2#5 2 8 26#5

def finishCallCode : List Op := [
  .scalar ⟨.addi 10 19 8, 4⟩, .scalar ⟨.add 11 0 2, 2⟩, .scalar ⟨.addi 12 2 64, 2⟩,
  .jal 1 290]

theorem loop_decoded : decodeRange expand 0xd2 1 = some loopCode := by decide +kernel
theorem tag_decoded : decodeRange expand 0xd6 5 = some tagCode := by decide +kernel
theorem first_header_decoded : decodeRange expand 0xe6 6 = some firstHeaderCode := by decide +kernel
theorem later_header_decoded : decodeRange expand 0xfc 4 = some laterHeaderCode := by decide +kernel
theorem previous_decoded : decodeRange expand 0x10a 9 = some previousCode := by decide +kernel
theorem pad_decoded : decodeRange expand 0x126 24 = some expandPadCode := by decide +kernel
theorem finish_call_decoded : decodeRange expand 0x176 4 = some finishCallCode := by decide +kernel

def loopState (s : CPU) : CPU := s.advance (if (s.reg 21).toNat ≤ (s.reg 24).toNat then 248 else 4)
def tagAddress (s : CPU) : Addr := s.reg 19 + 128#64 + s.reg 23
def tagState (s : CPU) : CPU :=
  let out := (s.write (s.mem.write8 (tagAddress s) ((s.reg 22).truncate 8))).put 5 (tagAddress s)
  (out.put 6 1).advance (if s.reg 22 = 1#64 then 16 else 38)

def innerHeaders (s : CPU) (first : Bool) : Arm64.Memory :=
  let offset : Addr := if first then 56 else 24
  let count := s.reg 23 + if first then 65#64 else 97#64
  (s.mem.write64 (s.reg 19 + 16#64) offset).write64 (s.reg 19 + 24#64) count

def headerState (s : CPU) (first : Bool) : CPU :=
  let count := s.reg 23 + if first then 65#64 else 97#64
  let out := (s.write (innerHeaders s first)).put 5 count
  if first then (out.put 29 (s.reg 19 + 64#64)).advance 64 else out.advance 14

def finishCallState (base : Addr) (s : CPU) : CPU :=
  let out := (((s.put 10 (s.reg 19 + 8#64)).put 11 (s.reg 2)).put 12 (s.reg 2 + 64#64)).put 1 (s.pc + 12#64)
  setPC out (routineAddress base finish)

theorem loop_effect (s : CPU) : runOps loopCode s = loopState s := by
  simp [loopCode, loopState, runOps, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, BitVec.ult]
  split <;> rfl

theorem tag_effect (s : CPU) : runOps tagCode s = tagState s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) only [tagCode, tagState, tagAddress, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store, Branch.taken,
    reg_put, reg_advance, reg_write, memory_advance, memory_put, zero, BitVec.add_zero, BitVec.zero_add,
    if_true, if_false]
  by_cases first : s.reg 22#5 = 1#64 <;>
    simp (config := {decide := true}) [first, CPU.put, CPU.write, CPU.advance, Vector.set_set, BitVec.add_assoc]

theorem header_effect (s : CPU) (first : Bool) :
    runOps (if first then firstHeaderCode else laterHeaderCode) s = headerState s first := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  cases first <;> simp (config := {decide := true}) only [firstHeaderCode, laterHeaderCode, headerState,
    innerHeaders, runOps, List.foldl_cons, List.foldl_nil, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Width.store, reg_put, reg_advance, reg_write, memory_advance, memory_put, zero, BitVec.zero_add, if_true,
    if_false, Bool.false_eq_true]
  all_goals simp [CPU.put, CPU.advance, CPU.write, Vector.set_set, BitVec.add_assoc, zero]

theorem finish_call_effect (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x176#64) :
    runOps finishCallCode s = finishCallState base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  have atFinish : s.pc + 8#64 + 290#64 = routineAddress base finish := by
    have off : BitVec.ofInt 64 expand.offset + (0x176#64 + (8#64 + 290#64)) =
        BitVec.ofInt 64 finish.offset := by decide +kernel
    simp only [pc, routineAddress, BitVec.add_assoc, off]
  simp (config := {decide := true}) only [finishCallCode, finishCallState, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put, reg_advance, reg_write, pc_put, pc_advance,
    zero, BitVec.zero_add, if_true, if_false]
  have jump : s.pc + 4#64 + 2#64 + 2#64 + 290#64 = routineAddress base finish := by
    simpa only [BitVec.add_assoc] using atFinish
  have link : s.pc + 4#64 + 2#64 + 2#64 + 4#64 = s.pc + 12#64 := by simp only [BitVec.add_assoc]; rfl
  have target : s.pc + 4#64 + 2#64 + 2#64 + (OfNat.ofNat 290 : BitVec 64) = routineAddress base finish := jump
  simp only [CPU.advance, CPU.put, setPC, link, target, zero, BitVec.zero_add]
  rw [show (0 : Addr) + s.reg 2 = s.reg 2 from BitVec.zero_add _]
  rfl

private theorem fetched {base off s ops} (grant : RoutineGrant base expand s.mem)
    (ready : RangeReady expand base s.mem off s ops) :
    ProgramExecution base s (runOpsEvents ops s) (runOps ops s) :=
  linked_ready_range_executes expand base off s ops (by simp [localBodies]) grant.loaded
    (routine_readonly_of_exec grant.executable) ready

theorem loop_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0xd2#64)
    (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents loopCode s) (loopState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0xd2 s loopCode := by
    unfold loopCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← loop_effect]
  exact fetched code ready

theorem tag_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0xd6#64)
    (code : RoutineGrant base expand s.mem)
    (writable : (Access.write (tagAddress s) .byte).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents tagCode s) (tagState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have atTag : (Access.write (s.reg 19 + (128#64 + (s.reg 23 + 0#64))) .byte).permitted s.mem = true := by
    change (Access.write (s.reg 19 + (128#64 + (s.reg 23 + 0#64))) .byte).permitted s.mem = true
    rw [BitVec.add_zero, ← BitVec.add_assoc]
    exact writable
  have ready : RangeReady expand base s.mem 0xd6 s tagCode := by
    unfold tagCode
    hmac_range_permissions pc aligned exec atTag atTag atTag atTag
  rw [← tag_effect]
  exact fetched code ready

theorem header_fetched (base : Addr) (s : CPU) (first : Bool)
    (pc : s.pc = routineAddress base expand + (if first then 0xe6#64 else 0xfc#64))
    (code : RoutineGrant base expand s.mem)
    (w16 : (Access.write (s.reg 19 + 16#64) .double).permitted s.mem = true)
    (w24 : (Access.write (s.reg 19 + 24#64) .double).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents (if first then firstHeaderCode else laterHeaderCode) s)
      (headerState s first) := by
  have aligned := code.aligned
  have exec := code.executable
  rw [← header_effect]
  cases first
  · have pc : s.pc = routineAddress base expand + 0xfc#64 := pc
    have ready : RangeReady expand base s.mem 0xfc s laterHeaderCode := by
      unfold laterHeaderCode
      hmac_range_permissions pc aligned exec w16 w24 w16 w24
    exact fetched code ready
  · have pc : s.pc = routineAddress base expand + 0xe6#64 := pc
    have ready : RangeReady expand base s.mem 0xe6 s firstHeaderCode := by
      unfold firstHeaderCode
      hmac_range_permissions pc aligned exec w16 w24 w16 w24
    exact fetched code ready

theorem previous_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x10a#64)
    (code : RoutineGrant base expand s.mem)
    (readAligned : (s.reg 2).toNat % 8 = 0)
    (writeAligned : (s.reg 19).toNat % 8 = 0)
    (readable : s.mem.canRead (s.reg 2) 96 = true)
    (writable : s.mem.canWrite (s.reg 19) 128 = true) :
    ProgramExecution base s (runOpsEvents previousCode s) (runOps previousCode s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x10a s previousCode := by
    unfold previousCode
    hmac_range_permissions pc aligned exec readAligned readable writeAligned writable
  exact fetched code ready

theorem pad_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x126#64)
    (code : RoutineGrant base expand s.mem)
    (readAligned : (s.reg 2).toNat % 8 = 0) (writeAligned : (s.reg 29).toNat % 8 = 0)
    (readable : s.mem.canRead (s.reg 2) 64 = true) (writable : s.mem.canWrite (s.reg 29) 64 = true) :
    ProgramExecution base s (runOpsEvents expandPadCode s) (runOps expandPadCode s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x126 s expandPadCode := by
    simp only [expandPadCode, padCode, padWord, List.cons_append, List.nil_append]
    hmac_range_permissions pc aligned exec readAligned readable writeAligned writable
  exact fetched code ready

theorem finish_call_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x176#64) (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents finishCallCode s) (finishCallState base s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x176 s finishCallCode := by
    unfold finishCallCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← finish_call_effect base s pc]
  exact fetched code ready

end Crypto.HKDFSHA256.RISCV64
