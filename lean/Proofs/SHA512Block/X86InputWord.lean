import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86Code
import Proofs.X86_64.Memory64

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def indexedAddress (reg : GPR) : Ea :=
  {base := some reg, index := some .rbp, scale := .s8}

def readAddress (s : Cpu) := (indexedAddress .rsi).addr s s.rip
def writeAddress (s : Cpu) := (indexedAddress .rsp).addr s s.rip

def unpackWord : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (indexedAddress .rsi)), 4⟩,
    ⟨.bswap .q .rax, 3⟩, ⟨.mov .q (.mem (indexedAddress .rsp)) (.reg .rax), 4⟩]
def unpackWordLatch : List Instr :=
  [⟨.un .inc .q (.reg .rbp), 3⟩, ⟨.bin .cmp .q (.reg .rbp) (.imm 16#64), 4⟩,
    ⟨.jcc .b (-20#64), 2⟩]
def unpackWordImage := (Crypto.SHA512Blocks.Image.X86_64.drop 12).take 6

theorem unpackWord_decodes :
    unpackWordImage.mapM decodeChunk = some (unpackWord ++ unpackWordLatch) := by decide +kernel

private theorem swapWord (value : BitVec 64) :
    Value.bswap .q value = Arm64.rev64 value := by
  unfold Value.bswap Value.byteRev Arm64.rev64
  simp only [Value.trunc_q, Size.bytes, show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,
    List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  interval_cases i <;> simp (config := {decide := true})

def loadedWord (s : Cpu) := Arm64.rev64 ((byteView s.mem).read64 (readAddress s))

structure WordLoadView (s out : Cpu) : Prop where
  registers : out.regs = s.regs.set .rax (loadedWord s)
  memory : byteView out.mem = (byteView s.mem).write64 (writeAddress s) (loadedWord s)
  actualMemory : out.mem = s.mem.writeSize .q (writeAddress s) (loadedWord s)
  pc : out.rip = s.rip + 11#64
  live : out.ms = none

theorem unpackLoad_step (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem (indexedAddress .rsi)),4⟩ s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (readAddress s)), rip := s.rip + 4#64} := by
  simp [readAddress, indexedAddress, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.trunc_q, Value.writeView_q, Ea.addr, Ea.offset, Scale.toVal]

theorem unpackSwap_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bswap .q .rax,3⟩ s =
      {s with regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax)), rip := s.rip + 3#64} := by
  simp [X86.step, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.trunc_q, Value.writeView_q, swapWord]

private theorem storeStep (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem (indexedAddress .rsp)) (.reg .rax),4⟩ s =
      {s with mem := s.mem.writeSize .q (writeAddress s) (s.regs.get .rax), rip := s.rip + 4#64} := by
  simp [writeAddress, indexedAddress, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Value.trunc_q, Ea.addr,
    Ea.offset, Scale.toVal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unpackWord_effect (s : Cpu) (live : s.ms = none) : WordLoadView s (run unpackWord s) := by
  let a : Cpu := {s with regs := s.regs.set .rax (s.mem.readSize .q (readAddress s)), rip := s.rip + 4#64}
  let b : Cpu := {a with regs := a.regs.set .rax (Arm64.rev64 (a.regs.get .rax)), rip := a.rip + 3#64}
  have runShape : run unpackWord s = step ⟨.mov .q (.mem (indexedAddress .rsp)) (.reg .rax),4⟩ b := by
    simp only [unpackWord, run, List.foldl_cons, List.foldl_nil,
      show step ⟨.mov .q (.reg .rax) (.mem (indexedAddress .rsi)),4⟩ s = a from unpackLoad_step s live,
      show step ⟨.bswap .q .rax, 3⟩ a = b from unpackSwap_step a live]
  rw [runShape, storeStep b live]
  have before : b.regs.get .rax = loadedWord s := by
    simp only [b, a, Regs.get_set_same, loadedWord, byteView_read64]
  have address : writeAddress b = writeAddress s := by
    simp [b,a,writeAddress,indexedAddress,Ea.addr,Ea.offset, Scale.toVal,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rbp)]
  refine ⟨?_, ?_, ?_, ?_, live⟩
  · change b.regs = s.regs.set .rax (loadedWord s)
    simp [b,a,loadedWord, ← byteView_read64, Regs.get_set_same, Regs.set_set_same]
  · simp only [byteView_write64, before, address]
    rfl
  · simp only [before, address]
    rfl
  · simp [b,a,BitVec.add_assoc]

end Crypto.SHA512Block.X86_64
