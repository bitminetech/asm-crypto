import Proofs.SHA512Block.X86OneBlockStop

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.SHA512Block.X86_64

structure GateView (s out : Cpu) : Prop where
  registers : out.regs = s.regs
  memory : out.mem = s.mem
  live : out.ms = none
  cursor : out.rip = s.rip + (if s.regs.get .rdx = 0#64 then 1095#64 else 9#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blockGate_effect (s : Cpu) (live : s.ms = none)
    (skip : s.regs.get .rdx = 0#64 → canonical (s.rip + 1095#64) = true) :
    GateView s (run blockGateCode s) := by
  by_cases empty : s.regs.get .rdx = 0#64 <;>
    constructor <;>
      simp (config := {decide := true}) [blockGateCode, run, step, Cpu.stopped, live, Cpu.getReg,
        Cpu.readOperand, Cpu.setFlags, Cpu.setRip, Value.trunc_q, Flags.logic, Flags.fromResult,
        Value.isZero, Cc.eval, Cpu.setRipChecked, empty, BitVec.add_assoc, skip]

structure LatchView (s out : Cpu) (remaining : Val) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  registers : out.regs = s.regs.set .rsi (s.regs.get .rsi + 128#64)
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rsp + 640#64) remaining
  live : out.ms = none
  cursor : out.rip = s.rip + (if remaining = 0#64 then 18#64 else -1060#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blockLatch_effect (s : Cpu) (remaining : Val) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rsp + 640#64) = remaining + 1#64)
    (back : remaining ≠ 0#64 → canonical (s.rip + (-1060#64)) = true) :
    LatchView s (run blockLoopEndCode s) remaining := by
  have route : run blockLoopEndCode s = run ([⟨.un .dec .q (.mem blockCountSlot), 8⟩,
    ⟨.jcc .ne (-1078#64), 6⟩] : List Instr)
      (step ⟨.bin .sub .q (.reg .rsi) (.imm (-128#64)), 4⟩ s) := rfl
  rw [route, advanceSource_effect s live]
  let mid := advanceSource s
  have reduced : remaining + 1#64 - 1#64 = remaining := BitVec.add_sub_cancel _ _
  have dec : step ⟨.un .dec .q (.mem blockCountSlot), 8⟩ mid = {
      mid with
      mem := s.mem.writeSize .q (s.regs.get .rsp + 640#64) remaining
      flags := Flags.dec .q (remaining + 1#64) mid.flags
      rip := mid.rip + 8#64 } := by
    simp [step, Cpu.stopped, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Cpu.setFlags, Cpu.setRip, blockCountSlot, Ea.addr, Ea.offset,
      mid, advanceSource, Regs.get_set_ne, count, live, Flags.subResult, Value.trunc_q, reduced]
  have back' : remaining ≠ 0#64 → canonical (s.rip + 18446744073709550556#64) = true := back
  simp only [run, List.foldl_cons, List.foldl_nil, show advanceSource s = mid from rfl, dec]
  by_cases empty : remaining = 0#64 <;>
    constructor <;>
      simp [step, Cpu.stopped, Cpu.setRip, Cc.eval, Flags.dec, Flags.sub, Flags.subResult,
        Flags.fromResult, Value.isZero, Value.trunc_q, mid, advanceSource, live, Regs.get_set_ne,
        Cpu.setRipChecked, BitVec.add_assoc, BitVec.sub_eq_add_neg, empty, back']

end Crypto.SHA512OneShot.X86_64
