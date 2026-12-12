import Proofs.Ed25519PointDecode.X86Control
import Proofs.Ed25519PointDecode.X86Reject

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.HMACSHA256.X86_64
  (returnCode restoredState restored_stack_and_link restored_live restored_status restored_register)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.X86_64 (savedReg)

def writeWords (m : Mem) (base : Val) (word : Nat → Val) : Nat → Mem
  | 0 => m
  | n + 1 => (writeWords m base word n).writeSize .q (base + BitVec.ofNat 64 (8 * n)) (word n)

def constants (value i : Nat) : Val := if i = 0 then BitVec.ofNat 64 value else 0#64

def initializedMemory (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  writeWords (writeWords s.mem (sp + 288#64) (constants 0) 4) (sp + 320#64) (constants 1) 4

set_option maxHeartbeats 2500000 in
theorem initializeConstants_effect (s : Cpu) (live : s.ms = none) :
    let t := run initializeConstants s
    t.rip = s.rip + 96#64 ∧ t.mem = initializedMemory s ∧ t.regs = s.regs ∧ t.ms = none := by
  simp only [initializeConstants, stackImmediate, stackOperand, run, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q, wellFormed2, Operand.isMem, initializedMemory,
    writeWords, constants, BitVec.add_assoc]

theorem success_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 8#64) = true) :
    let t := run success s
    t.rip = s.rip + 8#64 ∧ t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rax = 0#64 ∧
    ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r := by
  simp only [success, run, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.getReg,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView,
    Regs.get_set_same, Regs.get_set_ne, Flags.fromResult, Flags.logic, Cpu.undefBit, target,
    BitVec.add_assoc, wellFormed2, Operand.isMem]
  intro r different
  exact Regs.get_set_ne _ _ _ _ (Ne.symm different)

theorem successfulReturn_effect (s : Cpu) (live : s.ms = none)
    (epilogue : canonical (s.rip + 8#64) = true)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 360#64 + 48#64)) = true) :
    let t := run (success ++ returnCode 360#64 7) s
    t.rip = s.mem.readSize .q (s.regs.get .rsp + 360#64 + 48#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rax = 0#64 ∧
    t.regs.get .rsp = s.regs.get .rsp + 416#64 ∧
    ∀ i : Fin 6, t.regs.get (savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + 360#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let afterStatus := run success s
  obtain ⟨_, mem, stopped, status, reg⟩ := success_effect s live epilogue
  have sp : afterStatus.regs.get .rsp = s.regs.get .rsp := reg _ (by decide)
  have target : canonical (afterStatus.mem.readSize .q (afterStatus.regs.get .rsp + 360#64 + 48#64)) =
      true := by rw [sp, mem]; exact link
  simp only [show run (success ++ returnCode 360#64 7) s =
    run (returnCode 360#64 7) afterStatus by simp only [run, List.foldl_append, afterStatus]]
  have returned : run (returnCode 360#64 7) afterStatus = restoredState afterStatus 360#64 7 :=
    caller_leave_execution afterStatus 360#64 7 stopped target
  rw [returned]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link afterStatus 360#64 7
  refine ⟨pc.trans (by rw [sp, mem]), memory.trans mem, (restored_live _ _ _).trans stopped,
    (restored_status _ _ _).trans status, stack.trans (by rw [sp]; bv_omega), ?_⟩
  intro i
  rw [restored_register, sp, mem]


def copyWord (m : Mem) (src dst : Val) : Mem := m.writeSize .q dst (m.readSize .q src)

def copyWords (sp dst : Val) (source destination : Val) (m : Mem) : Nat → Mem
  | 0 => m
  | n + 1 =>
    copyWord (copyWords sp dst source destination m n)
      (sp + source + BitVec.ofNat 64 (8 * n)) (dst + destination + BitVec.ofNat 64 (8 * n))

def outputMemory (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let dst := s.regs.get .rbx
  let x := copyWords sp dst 96 0 s.mem 4
  let y := copyWords sp dst 0 32 x 4
  writeWords y (dst + 64#64) (constants 1) 4

set_option maxHeartbeats 4000000 in
theorem outputCoordinates_effect (s : Cpu) (live : s.ms = none) :
    let t := run outputCoordinates s
    t.rip = s.rip + 102#64 ∧ t.mem = outputMemory s ∧ t.ms = none ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 := by
  simp only [outputCoordinates, loadStack, stackOperand, storeOutput, outputImmediate,
    run, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Regs.get_set_same, Regs.get_set_ne, Ea.addr, Ea.offset,
    Value.trunc_q, Value.writeView_q, wellFormed2, Operand.isMem, outputMemory, copyWords,
    copyWord, writeWords, constants, BitVec.add_assoc]


end Crypto.Ed25519.PointDecode.X86_64
