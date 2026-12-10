import Proofs.BlsFp2SignBit.X86StandardEntry
import Proofs.BlsFp2SignBit.Arithmetic
import Proofs.BlsFpMul.X86Call
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append load_word_effect save_word_effect)

def scanInit : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp 48), 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scanCode : List Instr := scanInit ++ (List.replicate 6 foldWord).flatten

def emitCode : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, loadWord .rax .rsp 0 4,
   ⟨.cmov .e .q .rax (.reg .r12), 4⟩, saveWord .rbx 0 .rax 3,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

theorem select_split : selectSign = scanCode ++ emitCode := rfl

def scanned (s : Cpu) := execute scanCode s

def reduceOne (s : Cpu) : Val := s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)

theorem fold_effect (s : Cpu) (live : s.ms = none) :
    execute foldWord s = {s with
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
  reduced : (scanned s).regs.get .rax = (readLimbs s.mem (s.regs.get .rbp + 48#64)).orReduce
  memory : (scanned s).mem = s.mem
  kept (r : GPR) (na : r ≠ .rax) (nc : r ≠ .rcx) : (scanned s).regs.get r = s.regs.get r
  live : (scanned s).ms = none
  pc : (scanned s).rip = s.rip + 48#64

theorem start_effect (s : Cpu) (live : s.ms = none) :
    execute scanInit s = {s with
      regs := (s.regs.set .rcx (s.regs.get .rbp + 48#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 6#64} := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (step ⟨.lea .q .rcx (fromReg .rbp 48), 4⟩ s) = _
  rw [lea_from _ _ _ _ _ live, step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView, Value.trunc, BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : ScanFacts s := by
  have unfoldScans : (List.replicate 6 foldWord).flatten =
      foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ foldWord)))) := rfl
  constructor
  · simp (config := {decide := true}) [scanned, scanCode, unfoldScans, execute_append, start_effect _ live,
      fold_effect, reduceOne, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce,
      BitVec.add_assoc, BitVec.or_assoc, live]
  · simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live]
  · intro r na nc
    simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live,
      Regs.get_set_ne, Ne.symm na, Ne.symm nc]
  · simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live]
  · simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live, BitVec.add_assoc]

theorem cmove_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.cmov .e .q .rax (.reg .r12), 4⟩ s = {s with
      regs := s.regs.set .rax (if s.flags.zf then s.regs.get .r12 else s.regs.get .rax)
      rip := s.rip + 4#64} := by
  simp [step, Cpu.stopped, live, Cc.eval, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.writeView_q, Value.trunc_q]

structure EmitFacts (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rbx)
    (if s.regs.get .rax = 0#64 then s.regs.get .r12 else s.mem.readSize .q (s.regs.get .rsp))
  kept (r : GPR) (different : r ≠ .rax) : t.regs.get r = s.regs.get r
  live : t.ms = none
  status : t.regs.get .rax = 0#64
  pc : t.rip = s.rip + 16#64

set_option maxRecDepth 12000 in
theorem emit_effect (s : Cpu) (live : s.ms = none) : EmitFacts s (execute emitCode s) := by
  have test := step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)
  have afterTest : (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s).ms = none :=
    (congrArg Cpu.ms test).trans live
  have load := load_word_effect _ .rax .rsp 0 4 afterTest
  have afterLoad : (step (loadWord .rax .rsp 0 4)
      (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s)).ms = none :=
    (congrArg Cpu.ms load).trans afterTest
  have select := cmove_effect _ afterLoad
  have afterSelect := (congrArg Cpu.ms select).trans afterLoad
  have save := save_word_effect _ .rbx 0 .rax 3 afterSelect
  have afterSave := (congrArg Cpu.ms save).trans afterSelect
  change EmitFacts s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (step (saveWord .rbx 0 .rax 3)
    (step ⟨.cmov .e .q .rax (.reg .r12), 4⟩ (step (loadWord .rax .rsp 0 4)
      (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s)))))
  rw [step_xor_reg_reg .d .rax .rax (show Live _ from afterSave), save, select, load, test]
  constructor
  · simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
      Cpu.getReg, Flags.logic, Flags.fromResult, Value.isZero]
  · intro r different
    simp [Regs.get_set_ne, Ne.symm different]
  · exact live
  · simp [Value.writeView, Value.trunc, Regs.get_set_same]
  · simp [BitVec.add_assoc]

end Crypto.BlsFp2SignBit.X86_64.StandardCall
