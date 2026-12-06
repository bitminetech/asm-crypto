import Proofs.BlsG1Add.X86SelectCode
import Proofs.BlsG1Add.Select
import Proofs.BlsG1Double.X86Select

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1Add.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def cursorAddress (s : Cpu) (base : GPR) (disp : Val) : Val :=
  s.regs.get base+s.regs.get .rdi+disp

theorem index_load (s : Cpu) (dst base : GPR) (off : Val) (len : Nat) (running : s.ms = none) :
    step (indexedLoad dst base off len) s =
      {s with
        regs := s.regs.set dst (s.mem.readSize .q (cursorAddress s base off)),
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [indexedLoad, indexAddress, cursorAddress, step, Cpu.stopped, running, Cpu.readOperand,
    Cpu.readMem, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, wellFormed2, Operand.isMem, Scale.toVal, Value.writeView_q, Value.trunc_q,
    Cpu.writeOperand, BitVec.add_assoc, BitVec.add_comm]

def indexStore : Instr := ⟨.mov .q (.mem (indexAddress .r12)) (.reg .rax), 4⟩

theorem index_store (s : Cpu) (running : s.ms = none) :
    step indexStore s =
      {s with mem := s.mem.writeSize .q (cursorAddress s .r12 0) (s.regs.get .rax), rip := s.rip+4#64} := by
  simp [indexStore, indexAddress, cursorAddress, step, Cpu.stopped, running, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.getReg,
    Ea.addr, Ea.offset, wellFormed2, Operand.isMem, Scale.toVal, Value.writeView_q, Value.trunc_q, BitVec.add_assoc, BitVec.add_comm]

def testAndMove (flag dst source : GPR) : List Instr :=
  [⟨.bin .test .q (.reg flag) (.reg flag), 3⟩, ⟨.cmov .ne .q dst (.reg source), 4⟩]

theorem tested_move (s : Cpu) (flag dst src : GPR) (running : s.ms = none) :
    execute (testAndMove flag dst src) s =
      {s with
        regs := s.regs.set dst (if s.regs.get flag = 0#64 then s.regs.get dst else s.regs.get src),
        rip := s.rip+7#64,
        flags := Flags.logic .q (s.regs.get flag) (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  change step ⟨.cmov .ne .q dst (.reg src), 4⟩
    (step ⟨.bin .test .q (.reg flag) (.reg flag), 3⟩ s) = _
  rw [step_test_reg_reg .q flag flag (show Live s from running)]
  simp [step, Cpu.stopped, running, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.writeView_q, Value.trunc_q, BitVec.add_assoc]

def storeSequence : List Instr :=
  [indexedLoad .rax .r13 576 8, indexedLoad .rcx .r13 288 8, indexedLoad .rdx .r13 0 5] ++
  testAndMove .r9 .rdx .rcx ++ testAndMove .r10 .rax .rdx ++
  [indexedLoad .rcx .rbx 0 4] ++ testAndMove .r11 .rax .rcx ++
  [indexedLoad .rcx .rbp 0 5] ++ testAndMove .r8 .rax .rcx ++ [indexStore]

theorem selection_segment : checkedLoop.take 14 = storeSequence := rfl

def tracedWord (s : Cpu) : Val :=
  select (s.regs.get .r8 != 0#64) (s.regs.get .r11 != 0#64)
    (s.regs.get .r10 != 0#64) (s.regs.get .r9 != 0#64)
    (s.mem.readSize .q (cursorAddress s .rbx 0)) (s.mem.readSize .q (cursorAddress s .rbp 0))
    (s.mem.readSize .q (cursorAddress s .r13 576)) (s.mem.readSize .q (cursorAddress s .r13 288))
    (s.mem.readSize .q (cursorAddress s .r13 0))

theorem execute_single (i : Instr) (s : Cpu) : execute [i] s = step i s := rfl

def firstLoads : List Instr :=
  [indexedLoad .rax .r13 576 8, indexedLoad .rcx .r13 288 8, indexedLoad .rdx .r13 0 5]

theorem load_candidates (s : Cpu) (live : s.ms = none) :
    execute firstLoads s = {s with
      regs := ((s.regs.set .rax (s.mem.readSize .q (cursorAddress s .r13 576))).set
        .rcx (s.mem.readSize .q (cursorAddress s .r13 288))).set
        .rdx (s.mem.readSize .q (cursorAddress s .r13 0)),
      rip := s.rip+21#64} := by
  change step (indexedLoad .rdx .r13 0 5)
    (step (indexedLoad .rcx .r13 288 8) (step (indexedLoad .rax .r13 576 8) s)) = _
  simp (disch := assumption) only [index_load]
  simp [cursorAddress, Regs.get_set_ne, BitVec.add_assoc]

def overwrite (flag source : GPR) :=
  [indexedLoad .rcx source 0 (if source = .rbp then 5 else 4)] ++ testAndMove flag .rax .rcx

theorem overwrite_effect (s : Cpu) (flag source : GPR) (live : s.ms = none)
    (notCount : flag ≠ .rcx) :
    execute (overwrite flag source) s = {s with
      regs := (s.regs.set .rcx (s.mem.readSize .q (cursorAddress s source 0))).set
        .rax (if s.regs.get flag = 0#64 then s.regs.get .rax else s.mem.readSize .q (cursorAddress s source 0)),
      rip := s.rip + BitVec.ofNat 64 (if source = .rbp then 5 else 4)+7#64,
      flags := Flags.logic .q (s.regs.get flag) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  rw [overwrite, Crypto.Poly1305.X86_64.execute_append, execute_single, index_load _ _ _ _ _ live]
  simp (disch := assumption) only [tested_move]
  simp [Regs.get_set_ne, Regs.get_set_same, Ne.symm notCount]

theorem store_sequence_code : storeSequence =
    ((((firstLoads ++ testAndMove .r9 .rdx .rcx) ++ testAndMove .r10 .rax .rdx) ++
      overwrite .r11 .rbx) ++ overwrite .r8 .rbp) ++ [indexStore] := rfl

theorem word_result (s : Cpu) (running : s.ms = none) :
    (execute storeSequence s).mem = s.mem.writeSize .q (cursorAddress s .r12 0) (tracedWord s) := by
  have shape : storeSequence =
      ((((firstLoads ++ testAndMove .r9 .rdx .rcx) ++ testAndMove .r10 .rax .rdx) ++
        overwrite .r11 .rbx) ++ overwrite .r8 .rbp) ++ [indexStore] := rfl
  rw [shape]
  simp only [Crypto.Poly1305.X86_64.execute_append, execute_single]
  simp (disch := first | solve_by_elim | decide) only
    [load_candidates, tested_move, overwrite_effect, index_store]
  simp [cursorAddress, tracedWord, select, Regs.get_set_ne, Regs.get_set_same]

end Crypto.BlsG1Add.X86_64
