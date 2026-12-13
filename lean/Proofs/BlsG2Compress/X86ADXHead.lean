import Proofs.BlsG2Compress.X86ADXProgram
import Proofs.BlsG1Double.X86Select

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Double.X86_64 (fold_effect reduceOne)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def captured (s : Cpu) : Cpu := execute capture s

def scanned (s : Cpu) : Cpu := execute scan s

def marked (s : Cpu) : Cpu := execute mark s

def headEnd (s : Cpu) : Cpu := execute head s

structure Captured (s t : Cpu) : Prop where
  input : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp - 264#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 23#64

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5500000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (captured s) := by
  rw [captured, capture, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨running, atMoves, regs, mem⟩ := entered_caller_state s 216#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, running, live, atMoves, regs, mem,
      Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

theorem start_scan (s : Cpu) (live : s.ms = none) :
    execute scanInit s = {s with
      regs := (s.regs.set .rcx (s.regs.get .rbx + 192#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 9#64 } := by
  have lea : step ⟨.lea .q .rcx (fromReg .rbx 192), 7⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .rbx + 192#64), rip := s.rip+7#64} := by
    simp [step, Cpu.stopped, live, fromReg, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, BitVec.add_comm]
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (step ⟨.lea .q .rcx (fromReg .rbx 192), 7⟩ s) = _
  rw [lea, step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView, Value.trunc, BitVec.add_assoc]

structure Scanned (s t : Cpu) : Prop where
  reduced : t.regs.get .rax = ((readLimbs s.mem (s.regs.get .rbx + 192#64)).orReduce |||
    (readLimbs s.mem (s.regs.get .rbx + 240#64)).orReduce)
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 93#64

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : Scanned s (scanned s) := by
  have copies : (List.replicate 12 foldWord).flatten =
      foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord))))))))))) := rfl
  have fold (t : Cpu) (running : t.ms = none) : execute foldWord t = {t with
      regs := (t.regs.set .rax (reduceOne t)).set .rcx (t.regs.get .rcx + 8#64)
      flags := Flags.logic .q (reduceOne t) (t.oracle.bits t.oracle.cursor) t.flags
      oracle := {t.oracle with cursor := t.oracle.cursor+1}
      rip := t.rip+7#64 } := fold_effect t running
  constructor <;>
    simp (config := {decide := true}) [scanned, scan, copies, execute_append, start_scan _ live, fold,
      reduceOne, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce, BitVec.add_assoc, BitVec.or_assoc, live]

structure Marked (s t : Cpu) : Prop where
  mask : t.regs.get .r12 = if s.regs.get .rax = 0#64 then 192#64 else 128#64
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip+18#64

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem mark_effect (s : Cpu) (live : s.ms = none) : Marked s (marked s) := by
  let test := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s
  have tested : test = {s.undefBit.2 with
      flags := Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags, rip := s.rip+3#64} := by
    unfold test
    rw [step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)]
    simp [Cpu.getReg, Value.trunc_q, Cpu.undefBit, Oracle.draw]
  have eq : test.flags.zf = (s.regs.get .rax == 0#64) := by
    rw [tested]
    simp [Flags.logic, Flags.fromResult, Value.isZero]
  have remain : test.ms = none := by rw [tested]; exact live
  let defaultMask : Instr := ⟨.mov .d (.reg .r12) (.imm 128), 6⟩
  let zeroMask : Instr := ⟨.mov .d (.reg .rax) (.imm 192), 5⟩
  let setDefault := step defaultMask test
  let setZero := step zeroMask setDefault
  have first : setDefault = {test with regs := test.regs.set .r12 128#64, rip := test.rip+6#64} := by
    unfold setDefault defaultMask
    rw [step_mov_reg_imm .d .r12 128 (show Live test from remain)]
    rfl
  have ready : setDefault.ms = none := by rw [first]; exact remain
  have second : setZero = {setDefault with regs := setDefault.regs.set .rax 192#64, rip := setDefault.rip+5#64} := by
    unfold setZero zeroMask
    rw [step_mov_reg_imm .d .rax 192 (show Live setDefault from ready)]
    rfl
  have zeroLive : setZero.ms = none := by rw [second]; exact ready
  let value := if setZero.flags.zf then setZero.regs.get .rax else setZero.regs.get .r12
  have moveMask : step ⟨.cmov .e .q .r12 (.reg .rax), 4⟩ setZero =
      {setZero with regs := setZero.regs.set .r12 value, rip := setZero.rip+4#64} := by
    simp [step, Cpu.stopped, zeroLive, Cc.eval, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Value.trunc_q, Value.writeView_q, value]
  change Marked s (step ⟨.cmov .e .q .r12 (.reg .rax), 4⟩ setZero)
  rw [moveMask, second, first]
  have sameMem : test.mem = s.mem := by rw [tested]; rfl
  have sameRegs : test.regs = s.regs := by rw [tested]; rfl
  have testPC : test.rip = s.rip + 3#64 := by rw [tested]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
    eq, beq_iff_eq, sameRegs, sameMem, remain, testPC, BitVec.add_assoc, value, second, first]

end Crypto.BlsG2Compress.X86_64.ADX
