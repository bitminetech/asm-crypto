import Proofs.SHA512Block.X86CompressionReplay
import Proofs.Poly1305.X86CallerFrame
import Proofs.KzgCellIndices.X86Steps

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution enteredCaller entered_caller_state callerStack decodeChunk)
open Crypto.HMACSHA256.X86_64 (returnCode)

def blockCountSlot : Ea := {base := some .rsp, disp := 640#64}
def blockGateCode : List Instr := [⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩, ⟨.jcc .e 1086#64, 6⟩]
def blockSetupCode : List Instr := [⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩,
  ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩]
def blockLoopEndCode : List Instr := [⟨.bin .sub .q (.reg .rsi) (.imm (-128#64)), 4⟩,
  ⟨.un .dec .q (.mem blockCountSlot), 8⟩, ⟨.jcc .ne (-1078#64), 6⟩]
def blockEnterCode := callerEnter 648#64 7
def blockRestoreCode := returnCode 648#64 7

set_option maxRecDepth 8192 in
theorem oneBlock_decodes :
    (blockImage.take 7).mapM decodeChunk = some blockEnterCode ∧
      ((blockImage.drop 8).take 2).mapM decodeChunk = some blockGateCode ∧
      ((blockImage.drop 10).take 2).mapM decodeChunk = some blockSetupCode ∧
      ((blockImage.drop 326).take 3).mapM decodeChunk = some blockLoopEndCode ∧
      (blockImage.drop 330).mapM decodeChunk = some blockRestoreCode := by decide +kernel

def blockSaved (s : Cpu) := run blockEnterCode s
def blockPassed (s : Cpu) := run blockGateCode (blockSaved s)
def blockPrepared (s : Cpu) := run blockSetupCode (blockPassed s)
def blockCompressed (s : Cpu) := compressorDigest (blockPrepared s)
def blockReturning (s : Cpu) := run blockLoopEndCode (blockCompressed s)
def blockReturned (s : Cpu) := run blockRestoreCode (blockReturning s)

structure BlockGateView (s out : Cpu) : Prop where
  regs : out.regs = s.regs
  mem : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + 9#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blockGate_effect (s : Cpu) (one : s.regs.get .rdx = 1#64) (live : s.ms = none) :
    BlockGateView s (run blockGateCode s) := by
  constructor <;>
    simp (config := {decide := true}) [blockGateCode, run, step, Cpu.stopped, live, Cpu.getReg,
      Cpu.readOperand, Cpu.setFlags, Cpu.setRip, Value.trunc_q, Flags.logic, Flags.fromResult,
      Value.isZero, Cc.eval, one, BitVec.add_assoc]

structure BlockSetupView (s out : Cpu) : Prop where
  count : out.mem = s.mem.writeSize .q (s.regs.get .rsp + 640#64) (s.regs.get .rdx)
  stack : out.regs.get .rsp = s.regs.get .rsp
  hash : out.regs.get .rdi = s.regs.get .rdi
  source : out.regs.get .rsi = s.regs.get .rsi
  cursor : out.regs.get .rbp = 0#64
  live : out.ms = none
  pc : out.rip = s.rip + 10#64

private def savedCount (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.get .rsp + 640#64) (s.regs.get .rdx), rip := s.rip + 8#64}

private theorem saveCount_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩ s = savedCount s := by
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live (by decide) (by decide)]
  simp [savedCount, blockCountSlot, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

private theorem clearCounter_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ s = {
      s with
      regs := s.regs.set .rbp 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 2#64 } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.writeView, Value.trunc]

set_option maxRecDepth 8192 in
theorem blockSetup_effect (s : Cpu) (live : s.ms = none) :
    BlockSetupView s (run blockSetupCode s) := by
  have route : run blockSetupCode s = step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
      (step ⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩ s) := rfl
  rw [route, saveCount_effect s live, clearCounter_effect (savedCount s) live]
  constructor <;> simp [savedCount, Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]

structure BlockEntryView (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = callerStack s 648#64
  hash : out.regs.get .rdi = s.regs.get .rdi
  source : out.regs.get .rsi = s.regs.get .rsi
  cursor : out.regs.get .rbp = 0#64
  live : out.ms = none
  pc : out.rip = s.rip + 36#64
  memory : out.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q (callerStack s 648#64 + 640#64) 1#64

theorem blockPrepared_effect (s : Cpu) (one : s.regs.get .rdx = 1#64) (live : s.ms = none) :
    BlockEntryView s (blockPrepared s) := by
  have saved : blockSaved s = enteredCaller s 648#64 7 := caller_enter_execution s _ _ live
  have begin := entered_caller_state s 648#64 7
  have ready : (blockSaved s).ms = none := by rw [saved, begin.1]; exact live
  have unchanged (r : GPR) (different : r ≠ .rsp) : (blockSaved s).regs.get r = s.regs.get r := by
    rw [saved, begin.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm different)]
  have gate := blockGate_effect (blockSaved s) ((unchanged .rdx (by decide)).trans one) ready
  have pre := blockSetup_effect (blockPassed s) gate.live
  have stack : (blockPassed s).regs.get .rsp = callerStack s 648#64 := by
    change (run blockGateCode (blockSaved s)).regs.get .rsp = _
    rw [gate.regs, saved, begin.2.2.1, Regs.get_set_same]
  refine ⟨pre.stack.trans stack, ?_, ?_, pre.cursor, pre.live, ?_, ?_⟩
  · rw [blockPrepared, pre.hash, show (blockPassed s).regs = _ from gate.regs, unchanged .rdi (by decide)]
  · rw [blockPrepared, pre.source, show (blockPassed s).regs = _ from gate.regs, unchanged .rsi (by decide)]
  · rw [blockPrepared, pre.pc, show (blockPassed s).rip = _ from gate.pc, saved, begin.2.1, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [blockPrepared, pre.count, stack, show (blockPassed s).regs = _ from gate.regs, unchanged .rdx (by decide), one,
      show (blockPassed s).mem = _ from gate.mem, saved, begin.2.2.2]

end Crypto.SHA512Block.X86_64
