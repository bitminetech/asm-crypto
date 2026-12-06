import Proofs.AES128GCMAD.Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.AES128GCMAD.X86_64

open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
open Crypto.AES128GCMAE.X86_64 (decodeChunk)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter move immediate loadWord move_effect immediate_effect load_word_effect)
open Crypto.HMACSHA256.X86_64 (returnCode)

def inputHeader : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx, move .r14 .r8,
    immediate .rax 3#64, loadWord .r15 .r12 16#64 5]

def outputHeader : List Instr := [immediate .rax 1#64, loadWord .rcx .r14 0#64 3]

private def subtract (reg : GPR) (amount : Val) : Instr :=
  ⟨.bin .sub .q (.reg reg) (.imm amount), 4⟩

private def underflow (offset : Val) : Instr := ⟨.jcc .b offset, 6⟩

def subtractTag : Instr := subtract .r15 16#64
def checkSealed : Instr := underflow 0x1e7#64
def subtractHeader : Instr := subtract .rcx 24#64
def checkCapacity : Instr := underflow 0x1d5#64
def compareLength : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r15), 3⟩
def checkLength : Instr := underflow 0x1cc#64

set_option maxRecDepth 10000 in
theorem guard_layout :
    let program := decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions
    (instructions.take 7).mapM decodeChunk = some (callerEnter 824#64 7) ∧
    ((instructions.drop 7).take 7).mapM decodeChunk = some inputHeader ∧
    instructionAt program 0x2a = some subtractTag ∧ instructionAt program 0x2e = some checkSealed ∧
    ((instructions.drop 16).take 2).mapM decodeChunk = some outputHeader ∧
    instructionAt program 0x3c = some subtractHeader ∧ instructionAt program 0x40 = some checkCapacity ∧
    instructionAt program 0x46 = some compareLength ∧ instructionAt program 0x49 = some checkLength ∧
    (instructions.drop (instructions.length - 8)).mapM decodeChunk = some (returnCode 824#64 7) := by
  decide +kernel

theorem subtract_step (s : Cpu) (reg : GPR) (amount : Val) (live : s.ms = none) :
    step (subtract reg amount) s = {s with
      regs := s.regs.set reg (s.regs.get reg - amount)
      flags := Flags.sub .q (s.regs.get reg) amount s.flags
      rip := s.rip + 4#64} := by
  simp [subtract, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.subResult, Value.writeView]

private theorem underflow_step (s : Cpu) (offset : Val) (live : s.ms = none)
    (target : canonical (s.rip + 6#64 + offset) = true) :
    step (underflow offset) s =
      {s with rip := if s.flags.cf then s.rip + 6#64 + offset else s.rip + 6#64} := by
  cases cf : s.flags.cf <;> simp [underflow, step, Cpu.stopped, live, Cc.eval, cf, Cpu.setRipChecked, Cpu.setRip]
  simp_all

private theorem unsigned_gate (s : Cpu) (reg : GPR) (amount offset : Val) (live : s.ms = none)
    (target : canonical (s.rip + 10#64 + offset) = true) :
    step (underflow offset) (step (subtract reg amount) s) = {s with
      regs := s.regs.set reg (s.regs.get reg - amount)
      flags := Flags.sub .q (s.regs.get reg) amount s.flags
      rip := if (s.regs.get reg).toNat < amount.toNat then s.rip + 10#64 + offset else s.rip + 10#64} := by
  let reduced := step (subtract reg amount) s
  have reducedLive : reduced.ms = none := by simpa [reduced, subtract_step s reg amount live] using live
  have branchTarget : canonical (reduced.rip + 6#64 + offset) = true := by
    simpa [reduced, subtract_step s reg amount live, BitVec.add_assoc, BitVec.reduceAdd] using target
  change step (underflow offset) reduced = _
  rw [underflow_step reduced offset reducedLive branchTarget]
  simp [reduced, subtract_step s reg amount live, Flags.sub, Flags.subCF, Value.uval, BitVec.add_assoc]

theorem input_length_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 0x1f1#64) = true) :
    step checkSealed (step subtractTag s) = {s with
      regs := s.regs.set .r15 (s.regs.get .r15 - 16#64)
      flags := Flags.sub .q (s.regs.get .r15) 16#64 s.flags
      rip := if (s.regs.get .r15).toNat < 16 then s.rip + 0x1f1#64 else s.rip + 10#64} := by
  simpa [checkSealed, subtractTag, BitVec.add_assoc] using unsigned_gate s .r15 16#64 0x1e7#64 live
    (by simpa [BitVec.add_assoc] using target)

theorem output_capacity_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 0x1df#64) = true) :
    step checkCapacity (step subtractHeader s) = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx - 24#64)
      flags := Flags.sub .q (s.regs.get .rcx) 24#64 s.flags
      rip := if (s.regs.get .rcx).toNat < 24 then s.rip + 0x1df#64 else s.rip + 10#64} := by
  simpa [checkCapacity, subtractHeader, BitVec.add_assoc] using unsigned_gate s .rcx 24#64 0x1d5#64 live
    (by simpa [BitVec.add_assoc] using target)


set_option maxRecDepth 8000 in
theorem input_header_effect (s : Cpu) (live : s.ms = none) :
    let out := execute inputHeader s
    out.regs.get .rax = 3#64 ∧ out.regs.get .r15 = s.mem.readSize .q (s.regs.get .rdx + 16#64) ∧
      out.regs.get .r14 = s.regs.get .r8 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.rip = s.rip + 25#64 ∧ out.ms = none := by
  simp only [inputHeader, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live),
    move_effect _ .r12 .rdx (by exact live), move_effect _ .r13 .rcx (by exact live), move_effect _ .r14 .r8 (by exact live)]
  rw [immediate_effect _ .rax 3#64 rfl (by exact live), load_word_effect _ .r15 .r12 16#64 5 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

theorem short_sealed_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 0x20a#64) = true)
    (short : (s.mem.readSize .q (s.regs.get .rdx + 16#64)).toNat < 16) :
    let loaded := execute inputHeader s
    let out := step checkSealed (step subtractTag loaded)
    out.rip = s.rip + 0x20a#64 ∧ out.regs.get .rax = 3#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none := by
  let loaded := execute inputHeader s
  obtain ⟨code, count, _, stack, memory, pc, active⟩ := input_header_effect s live
  have valid : canonical (loaded.rip + 0x1f1#64) = true := by
    rw [pc]
    simpa [BitVec.add_assoc] using target
  change loaded.regs.get .rax = _ at code
  change loaded.regs.get .r15 = _ at count
  change loaded.regs.get .rsp = _ at stack
  change loaded.mem = _ at memory
  change loaded.rip = _ at pc
  change loaded.ms = _ at active
  dsimp only
  rw [input_length_effect loaded active valid]
  simp (config := {decide := true}) [count, short, pc, code, stack, memory, active,
    Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 8000 in
theorem input_header_registers (s : Cpu) (live : s.ms = none) :
    (execute inputHeader s).regs = ((((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set
      .r12 (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8)).set .rax 3#64).set
      .r15 (s.mem.readSize .q (s.regs.get .rdx + 16#64)) := by
  simp only [inputHeader, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live), move_effect _ .r12 .rdx (by exact live),
    move_effect _ .r13 .rcx (by exact live), move_effect _ .r14 .r8 (by exact live),
    immediate_effect _ .rax 3#64 rfl (by exact live), load_word_effect _ .r15 .r12 16#64 5 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]

theorem output_header_fields (s : Cpu) (live : s.ms = none) :
    let out := execute outputHeader s
    out.regs = (s.regs.set .rax 1#64).set .rcx (s.mem.readSize .q (s.regs.get .r14)) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 8#64 := by
  simp only [outputHeader, execute, List.foldl_cons, List.foldl_nil]
  rw [immediate_effect _ .rax 1#64 rfl live, load_word_effect _ .rcx .r14 0#64 3 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc, live]

private theorem compare_step (s : Cpu) (live : s.ms = none) :
    step compareLength s = {s with
      flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .r15) s.flags, rip := s.rip + 3#64} := by
  simp [compareLength, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags]

theorem output_length_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 0x1d5#64) = true) :
    step checkLength (step compareLength s) = {s with
      flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .r15) s.flags,
      rip := if (s.regs.get .rcx).toNat < (s.regs.get .r15).toNat then s.rip + 0x1d5#64 else s.rip + 9#64} := by
  let compared := step compareLength s
  have active : compared.ms = none := by
    change (step compareLength s).ms = none
    rw [compare_step s live]
    exact live
  have valid : canonical (compared.rip + 6#64 + 0x1cc#64) = true := by
    simpa [compared, compare_step s live, BitVec.add_assoc] using target
  change step (underflow 0x1cc#64) compared = _
  rw [underflow_step compared _ active valid]
  simp [compared, compare_step s live, Flags.sub, Flags.subCF, Value.uval, BitVec.add_assoc]

end Crypto.AES128GCMAD.X86_64
