import Proofs.BlsSimpleSwu.X86StatusBranch
import Proofs.BlsG2Double.X86Select
import Proofs.BlsFpMul.X86Call
import Proofs.Poly1305.X86AeadEffects

set_option autoImplicit false

namespace Crypto.BlsSimpleSwu.X86_64

open Crypto.BlsG2Double.X86_64 (testWord reduceOne)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append load_word_effect save_word_effect)
private theorem lea_from (s : Cpu) (dst src : GPR) (offset : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst (fromReg src offset), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src + offset), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, live, Cpu.stopped, fromReg, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, BitVec.add_comm]

def scanInit : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp 288), 8⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scanCode : List Instr := scanInit ++ (List.replicate 12 testWord).flatten
def scanBranch : Instr := ⟨.jcc .ne 77, 2⟩
def scanned (s : Cpu) := execute scanCode s

theorem scan_shape_exact : scan = scanCode ++ [statusTest, scanBranch] := by decide +kernel

theorem fold_effect (s : Cpu) (live : s.ms = none) :
    execute testWord s = {s with
      regs := (s.regs.set .rax (reduceOne s)).set .rcx (s.regs.get .rcx + 8#64)
      flags := Flags.logic .q (reduceOne s) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
      rip := s.rip + 7#64 } := by
  have orStep := step_or_reg_op (s := s) (len := 3) .q .rax false
    (.mem (fromReg .rcx)) (show Live s from live) rfl
  change step ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩
    (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩ s) = _
  rw [orStep, lea_from _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [reduceOne, Regs.get_set_ne, Cpu.readMem, Cpu.readOperand,
    Cpu.getReg, Value.trunc_q, Value.writeView_q, Ea.addr, Ea.offset, fromReg, BitVec.add_assoc]

structure ScanFacts (s : Cpu) : Prop where
  reduced : (scanned s).regs.get .rax = ((readLimbs s.mem (s.regs.get .rsp + 288#64)).orReduce |||
    (readLimbs s.mem (s.regs.get .rsp + 336#64)).orReduce)
  memory : (scanned s).mem = s.mem
  kept (r : GPR) (na : r ≠ .rax) (nc : r ≠ .rcx) : (scanned s).regs.get r = s.regs.get r
  live : (scanned s).ms = none
  pc : (scanned s).rip = s.rip + 94#64

theorem start_effect (s : Cpu) (live : s.ms = none) :
    execute scanInit s = {s with
      regs := (s.regs.set .rcx (s.regs.get .rsp + 288#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 10#64} := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (step ⟨.lea .q .rcx (fromReg .rsp 288), 8⟩ s) = _
  rw [lea_from _ _ _ _ _ live, step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView, Value.trunc, BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : ScanFacts s := by
  constructor
  · simp (config := {decide := true}) [scanned, scanCode, execute_append, start_effect _ live,
      fold_effect, reduceOne, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce,
      BitVec.add_assoc, BitVec.or_assoc, live]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live]
  · intro r na nc
    simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live,
      Regs.get_set_ne, Ne.symm na, Ne.symm nc]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live, BitVec.add_assoc]

structure ScanRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = 0 then 5#64 else 82#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_zero (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 82#64) = true) :
    ScanRouted s (execute [statusTest,scanBranch] s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) ∧ Cc.e.eval mid.flags = (s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, ne, _⟩ := facts
  change ScanRouted s (step (scanBranch) mid)
  have taken : canonical (mid.rip + 79#64) = true := by
    rw [pos,BitVec.add_assoc]; exact target
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step (scanBranch) mid = {mid with rip := mid.rip + 2#64} := by
      simp [scanBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRip,Op.lockIllegal]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [zero,pos,BitVec.add_assoc]
  · have transition : step (scanBranch) mid = {mid with rip := mid.rip + (2#64 + 77#64)} := by
      simp [scanBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRipChecked,Op.lockIllegal,taken,BitVec.add_assoc]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [zero,pos,BitVec.add_assoc]

#print axioms scan_shape_exact
#print axioms fold_effect
#print axioms start_effect
#print axioms scan_effect
#print axioms route_zero

end Crypto.BlsSimpleSwu.X86_64
