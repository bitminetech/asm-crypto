import Proofs.SHA512Block.X86SeedCopyReplay
import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

private def baseMem (r : GPR) (off : Val) : Operand := .mem {base := some r, disp := off}

def updateSaveCode := callerEnter 8#64 4
def updateDescriptorCode : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rax) (baseMem .rsi 8), 4⟩,
    ⟨.mov .q (.reg .r12) (baseMem .rsi 16), 4⟩,
    ⟨.lea .q .rbp {base := some .rsi, index := some .rax}, 4⟩,
    ⟨.mov .q (.reg .rax) (baseMem .rbx 64), 4⟩, ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩,
    ⟨.bin .and .q (.reg .r13) (.imm 127#64), 4⟩, ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩,
    ⟨.mov .q (baseMem .rbx 64) (.reg .rax), 4⟩]
def updateNoPartialCode : List Instr :=
  [⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩, ⟨.jcc .e 74#64, 2⟩]
def updateNoBlocksCode : List Instr :=
  [⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩, ⟨.shift .shr .q (.reg .rdx) (.imm8 7#8), 4⟩,
    ⟨.jcc .e 21#64, 2⟩]
def updateCopyArgsCode : List Instr :=
  [⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩, ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩,
    ⟨.lea .q .rdi {base := some .rbx, disp := 72#64}, 4⟩]
def updateRestoreCode := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 8#64 4

set_option maxRecDepth 8192 in
theorem updateEntry_decodes :
    (updateImage.take 7).mapM seedDecode = some updateSaveCode ∧
    ((updateImage.drop 7).take 9).mapM seedDecode = some updateDescriptorCode ∧
    ((updateImage.drop 16).take 2).mapM seedDecode = some updateNoPartialCode ∧
    ((updateImage.drop 39).take 3).mapM seedDecode = some updateNoBlocksCode ∧
    ((updateImage.drop 48).take 3).mapM seedDecode = some updateCopyArgsCode ∧
    (updateImage.drop 59).mapM seedDecode = some updateRestoreCode := by decide +kernel

def updateSaved (s : Cpu) := run updateSaveCode s
def updateDescriptor (s : Cpu) := run updateDescriptorCode (updateSaved s)
def updateSkippedPartial (s : Cpu) := run updateNoPartialCode (updateDescriptor s)
def updateSkippedBlocks (s : Cpu) := run updateNoBlocksCode (updateSkippedPartial s)
def updateCopyStart (s : Cpu) := run updateCopyArgsCode (updateSkippedBlocks s)
def updateCopied (s : Cpu) := seedCopyDone (updateCopyStart s)
def updateReturned (s : Cpu) := run updateRestoreCode (updateCopied s)

structure SeedUpdatePlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : UpdateAccess base authority s updateSaveCode
  descriptor : UpdateAccess base authority (updateSaved s) updateDescriptorCode
  noPartial : UpdateAccess base authority (updateDescriptor s) updateNoPartialCode
  noBlocks : UpdateAccess base authority (updateSkippedPartial s) updateNoBlocksCode
  copyArgs : UpdateAccess base authority (updateSkippedBlocks s) updateCopyArgsCode
  copyBytes : SeedCopyPlacement base authority (updateCopyStart s)
  ret : UpdateAccess base authority (updateCopied s) updateRestoreCode

attribute [local irreducible] run seedCopyDone

set_option maxRecDepth 8192 in
theorem seedUpdate_replays (base : Val) (authority : Authority) (s : Cpu)
    (placement : SeedUpdatePlacement base authority s) : UpdatePath base authority s (updateReturned s) := by
  have save := SeedPath.fragment placement.save
  have descriptor := SeedPath.fragment placement.descriptor
  have noPartial := SeedPath.fragment placement.noPartial
  have noBlocks := SeedPath.fragment placement.noBlocks
  have copyArgs := SeedPath.fragment placement.copyArgs
  have data := seedCopyDone_replays base authority (updateCopyStart s) placement.copyBytes
  have ret := SeedPath.fragment placement.ret
  exact save.trans (descriptor.trans (noPartial.trans (noBlocks.trans (copyArgs.trans (data.trans ret)))))

open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)

private def updateDescriptorEvents (pc state descriptor : Val) : List Event :=
  [(pc, updateDescriptorCode[0]!, []),
   (pc + 3#64, updateDescriptorCode[1]!, [⟨false, descriptor + 8#64, 8⟩]),
   (pc + 7#64, updateDescriptorCode[2]!, [⟨false, descriptor + 16#64, 8⟩]),
   (pc + 11#64, updateDescriptorCode[3]!, []),
   (pc + 15#64, updateDescriptorCode[4]!, [⟨false, state + 64#64, 8⟩]),
   (pc + 19#64, updateDescriptorCode[5]!, []),
   (pc + 22#64, updateDescriptorCode[6]!, []),
   (pc + 26#64, updateDescriptorCode[7]!, []),
   (pc + 29#64, updateDescriptorCode[8]!, [⟨true, state + 64#64, 8⟩])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem updateDescriptor_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateDescriptorCode s =
      updateDescriptorEvents s.rip (s.regs.get .rdi) (s.regs.get .rsi) := by
  simp [blockObservation, updateDescriptorEvents, updateDescriptorCode, baseMem,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem updateDescriptor_observedMatch {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (state : s.regs.get .rdi = t.regs.get .rdi)
    (descriptor : s.regs.get .rsi = t.regs.get .rsi) :
    blockObservation updateDescriptorCode s = blockObservation updateDescriptorCode t := by
  rw [updateDescriptor_observed s ls, updateDescriptor_observed t lt, pc, state, descriptor]

theorem updateDescriptor_dataEvents (s : Cpu) (live : s.ms = none) :
    (blockObservation updateDescriptorCode s).flatMap (fun e => e.2.2) =
      [⟨false, s.regs.get .rsi + 8#64, 8⟩, ⟨false, s.regs.get .rsi + 16#64, 8⟩,
       ⟨false, s.regs.get .rdi + 64#64, 8⟩, ⟨true, s.regs.get .rdi + 64#64, 8⟩] := by
  rw [updateDescriptor_observed s live]
  rfl

def updateCountWord (s : Cpu) := s.mem.readSize .q (s.regs.get .rdi + 64#64)
def updateOffsetWord (s : Cpu) := s.mem.readSize .q (s.regs.get .rsi + 8#64)
def updateLengthWord (s : Cpu) := s.mem.readSize .q (s.regs.get .rsi + 16#64)

structure UpdateDescriptorView (s out : Cpu) : Prop where
  pc : out.rip = s.rip + 33#64
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  state : out.regs.get .rbx = s.regs.get .rdi
  source : out.regs.get .rbp = s.regs.get .rsi + updateOffsetWord s
  count : out.regs.get .r13 = updateCountWord s &&& 127#64
  length : out.regs.get .r12 = updateLengthWord s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem updateDescriptor_effect (s : Cpu) (live : s.ms = none) :
    UpdateDescriptorView s (run updateDescriptorCode s) := by
  constructor <;> simp [run, updateDescriptorCode, baseMem, updateCountWord, updateOffsetWord, updateLengthWord,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Ea.addr, Ea.offset, Scale.toVal, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

structure UpdateCopyArgsView (s out : Cpu) : Prop where
  pc : out.rip = s.rip + 11#64
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  source : out.regs.get .rbp = s.regs.get .rbp
  dest : out.regs.get .rdi = s.regs.get .rbx + 72#64
  count : out.regs.get .rcx = s.regs.get .r12 &&& 127#64

theorem updateCopyArgs_effect (s : Cpu) (live : s.ms = none) :
    UpdateCopyArgsView s (run updateCopyArgsCode s) := by
  constructor <;> simp [run, updateCopyArgsCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

end Crypto.SHA512Block.X86_64
