import Proofs.SHA512Block.X86OneBlockCall

namespace Crypto.SHA512Block.X86_64

open X86

def advanceSource (s : Cpu) : Cpu := {
  s with
  regs := s.regs.set .rsi (s.regs.get .rsi - (-128#64))
  flags := Flags.sub .q (s.regs.get .rsi) (-128#64) s.flags
  rip := s.rip + 4#64 }

theorem advanceSource_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsi) (.imm (-128#64)), 4⟩ s = advanceSource s := by
  rw [step_sub_reg_imm _ _ _ live]
  simp [advanceSource, Cpu.getReg, Value.writeView_q, Flags.subResult, Value.trunc_q]

structure BlockStopView (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  regs : out.regs = (s.regs.set .rsi (s.regs.get .rsi - (-128#64)))
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rsp + 640#64) 0#64
  live : out.ms = none
  pc : out.rip = s.rip + 18#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blockStop_effect (s : Cpu) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rsp + 640#64) = 1#64) :
    BlockStopView s (run blockLoopEndCode s) := by
  have route : run blockLoopEndCode s = run ([⟨.un .dec .q (.mem blockCountSlot), 8⟩,
    ⟨.jcc .ne (-1078#64), 6⟩] : List Instr) (step ⟨.bin .sub .q (.reg .rsi) (.imm (-128#64)), 4⟩ s) := rfl
  rw [route, advanceSource_effect s live]
  let mid := advanceSource s
  have countWord : mid.mem.readSize .q (mid.regs.get .rsp + 640#64) = 1#64 := by
    simpa [mid, advanceSource, Regs.get_set_ne] using count
  have active : mid.ms = none := live
  have dec : step ⟨.un .dec .q (.mem blockCountSlot), 8⟩ mid = {
      mid with
      mem := s.mem.writeSize .q (s.regs.get .rsp + 640#64) 0#64
      flags := Flags.dec .q 1#64 mid.flags
      rip := mid.rip + 8#64 } := by
    simp [step, Cpu.stopped, active, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Cpu.setFlags, Cpu.setRip, blockCountSlot, Ea.addr, Ea.offset, countWord,
      mid, advanceSource, Regs.get_set_ne, count, live, Flags.subResult, Value.trunc_q]
  simp only [run, List.foldl_cons, List.foldl_nil, show advanceSource s = mid from rfl, dec]
  constructor <;>
    simp [step, Cpu.stopped, Cpu.setRip, Cc.eval, Flags.dec, Flags.sub, Flags.subResult, Flags.fromResult,
      Value.isZero, Value.trunc_q, mid, advanceSource, live, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.SHA512Block.X86_64
