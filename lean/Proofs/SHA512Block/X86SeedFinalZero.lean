import Proofs.SHA512Block.X86SeedFinalImages
import Proofs.KzgCellIndices.X86Steps
import Proofs.SHA512Block.X86BlockPublicReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (below)

def zeroTested (s : Cpu) := run finalZeroTest s

structure ZeroTestView (s out : Cpu) : Prop where
  regs : out.regs = s.regs
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + (if (s.regs.get .rcx).toNat < 128 then 9#64 else 19#64)

theorem zeroTest_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 19#64) = true) : ZeroTestView s (zeroTested s) := by
  let cmp : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 128#64), 7⟩
  let test : Cpu := step cmp s
  have mid : test = {s with
      flags := Flags.sub .q (s.regs.get .rcx) 128#64 s.flags
      rip := s.rip + 7#64} := by
    simp [test, cmp, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip]
  have pc : test.rip + 2#64 + 10#64 = s.rip + 19#64 := by rw [mid, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have testLive : test.ms = none := by rw [mid]; exact live
  have selected : Cc.ae.eval test.flags = !(decide ((s.regs.get .rcx).toNat < 128)) := by
    rw [mid]
    change Bool.not (Cc.b.eval (Flags.sub .q (s.regs.get .rcx) 128#64 s.flags)) = _
    rw [below]
    rfl
  have shape : zeroTested s = step ⟨.jcc .ae 10#64, 2⟩ test := rfl
  rw [shape, step_jcc _ _ testLive (fun _ => by rwa [pc]), selected, pc]
  by_cases small : (s.regs.get .rcx).toNat < 128 <;>
    constructor <;> simp [small, mid, live, BitVec.add_assoc]

private def clearByte : Instr := ⟨.mov .b (.mem {base := some .r12, index := some .rcx}) (.imm 0#64), 5⟩
private def advanceIndex : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
private def zeroBack : Instr := ⟨.jmp (.rel (-19#64)), 2⟩

private theorem clearByte_effect (s : Cpu) (live : s.ms = none) :
    step clearByte s = {s with
      rip := s.rip + 5#64
      mem := s.mem.write (s.regs.get .r12 + s.regs.get .rcx) 0#8} := by
  simp [clearByte, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Mem.writeSize, Size.bytes, Mem.writeN,
    Value.trunc]

private theorem advanceIndex_effect (s : Cpu) (live : s.ms = none) :
    step advanceIndex s = {s with
      rip := s.rip + 3#64
      regs := s.regs.set .rcx (s.regs.get .rcx + 1#64)
      flags := Flags.inc .q (s.regs.get .rcx) s.flags} := by
  simp [advanceIndex, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Flags.addResult]

private theorem zeroBack_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 2#64 + (-19#64)) = true) :
    step zeroBack s = {s with rip := s.rip + 2#64 + (-19#64)} := by
  change canonical (s.rip + 2#64 + 18446744073709551597#64) = true at target
  simp [zeroBack, step, Cpu.stopped, live, Cpu.setRipChecked, target]

def zeroIteration (s : Cpu) := run finalZeroByte (zeroTested s)

structure ZeroIterationView (s out : Cpu) : Prop where
  memory : out.mem = s.mem.write (s.regs.get .r12 + s.regs.get .rcx) 0#8
  buffer : out.regs.get .r12 = s.regs.get .r12
  count : out.regs.get .rcx = s.regs.get .rcx + 1#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  pc : out.rip = s.rip
  live : out.ms = none

theorem zeroIteration_effect (s : Cpu) (live : s.ms = none) (beforeEnd : (s.regs.get .rcx).toNat < 128)
    (loop : canonical s.rip = true) (exit : canonical (s.rip + 19#64) = true) :
    ZeroIterationView s (zeroIteration s) := by
  let tested := zeroTested s
  let cleared := step clearByte tested
  let next := step advanceIndex cleared
  have test := zeroTest_effect s live exit
  have wrote := clearByte_effect tested test.live
  have moved := advanceIndex_effect cleared (by rw [show cleared = _ from wrote]; exact test.live)
  have pc : next.rip + 2#64 + (-19#64) = s.rip := by
    rw [show next = _ from moved, show cleared = _ from wrote, show tested.rip = _ from test.pc, if_pos beforeEnd]
    simp only [BitVec.add_assoc]
    rw [show 9#64 + (5#64 + (3#64 + (2#64 + (-19#64)))) = 0#64 from rfl, BitVec.add_zero]
  have awake : next.ms = none := by rw [show next = _ from moved, show cleared = _ from wrote]; exact test.live
  have last := zeroBack_effect next awake (pc ▸ loop)
  have seq : zeroIteration s = step zeroBack next := rfl
  rw [seq, last]
  refine ⟨?_, ?_, ?_, ?_, pc, awake⟩ <;>
    rw [show next = _ from moved, show cleared = _ from wrote, show tested.regs = _ from test.regs]
  · rw [show tested.mem = _ from test.memory]
  all_goals simp [Regs.get_set_same, Regs.get_set_ne]

theorem zeroIteration_keepsReg (s : Cpu) (live : s.ms = none) (beforeEnd : (s.regs.get .rcx).toNat < 128)
    (loop : canonical s.rip = true) (exit : canonical (s.rip + 19#64) = true)
    (r : GPR) (notIndex : r ≠ .rcx) : (zeroIteration s).regs.get r = s.regs.get r := by
  let tested := zeroTested s
  let cleared := step clearByte tested
  let next := step advanceIndex cleared
  have test := zeroTest_effect s live exit
  have wrote := clearByte_effect tested test.live
  have moved := advanceIndex_effect cleared (by rw [show cleared = _ from wrote]; exact test.live)
  have pc : next.rip + 2#64 + (-19#64) = s.rip := by
    rw [show next = _ from moved, show cleared = _ from wrote, show tested.rip = _ from test.pc, if_pos beforeEnd]
    simp only [BitVec.add_assoc]
    rw [show 9#64 + (5#64 + (3#64 + (2#64 + (-19#64)))) = 0#64 from rfl, BitVec.add_zero]
  have awake : next.ms = none := by rw [show next = _ from moved, show cleared = _ from wrote]; exact test.live
  have last := zeroBack_effect next awake (pc ▸ loop)
  have seq : zeroIteration s = step zeroBack next := rfl
  rw [seq, last, show next = _ from moved, show cleared = _ from wrote, show tested.regs = _ from test.regs]
  exact Regs.get_set_ne _ _ _ _ (Ne.symm notIndex)

open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private def zeroTestEvents (pc : Val) : List Event :=
  [(pc, finalZeroTest[0]!, []), (pc + 7#64, finalZeroTest[1]!, [])]

theorem zeroTest_observed (s : Cpu) (live : s.ms = none) :
    blockObservation finalZeroTest s = zeroTestEvents s.rip := by
  simp [finalZeroTest, blockObservation, zeroTestEvents, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]

theorem zeroTest_observedMatch {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation finalZeroTest s = blockObservation finalZeroTest t := by
  rw [zeroTest_observed s ls, zeroTest_observed t lt, pc]

def zeroByteEvents (pc target : Val) : List Event :=
  [(pc, clearByte, [⟨true, target, 1⟩]), (pc + 5#64, advanceIndex, []), (pc + 8#64, zeroBack, [])]

theorem zeroByte_observed (s : Cpu) (live : s.ms = none) :
    blockObservation finalZeroByte s = zeroByteEvents s.rip (s.regs.get .r12 + s.regs.get .rcx) := by
  let cleared := step clearByte s
  let advanced := step advanceIndex cleared
  have first : cleared = _ := clearByte_effect s live
  have second : advanced = _ := advanceIndex_effect cleared (by rw [first]; exact live)
  change [(s.rip, clearByte, (localAccesses s clearByte).getD []),
    (cleared.rip, advanceIndex, []), (advanced.rip, zeroBack, [])] = _
  rw [second, first]
  simp [zeroByteEvents, clearByte, advanceIndex, zeroBack, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc]

theorem zeroByte_observedMatch {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (buffer : s.regs.get .r12 = t.regs.get .r12) (index : s.regs.get .rcx = t.regs.get .rcx) :
    blockObservation finalZeroByte s = blockObservation finalZeroByte t := by
  rw [zeroByte_observed s ls, zeroByte_observed t lt, pc, buffer, index]

end Crypto.SHA512Block.X86_64
