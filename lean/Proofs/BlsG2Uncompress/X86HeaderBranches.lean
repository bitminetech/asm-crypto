import Proofs.BlsG2Uncompress.X86Capture

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

inductive HeaderTest where
  | compressed | infinity | infinityHeader

def HeaderTest.offset : HeaderTest → Nat
  | .compressed => 0x1b
  | .infinity => 0x28
  | .infinityHeader => 0x35

def HeaderTest.displacement : HeaderTest → Val
  | .compressed => 0x59b
  | .infinity => 0x181
  | .infinityHeader => 0x581

def HeaderTest.condition : HeaderTest → Cc
  | .compressed | .infinity => .e
  | .infinityHeader => .ne

def HeaderTest.check : HeaderTest → Instr
  | .compressed => ⟨.bin .test .d (.reg .r12) (.imm 128), 7⟩
  | .infinity => ⟨.bin .test .d (.reg .r12) (.imm 64), 7⟩
  | .infinityHeader => ⟨.bin .cmp .d (.reg .r12) (.imm 192), 7⟩

def HeaderTest.branch (test : HeaderTest) : Instr := ⟨.jcc test.condition test.displacement, 6⟩

def HeaderTest.taken (test : HeaderTest) (word : Val) : Bool :=
  match test with
  | .compressed => (word &&& 128#64) == 0#64
  | .infinity => (word &&& 64#64) == 0#64
  | .infinityHeader => !(((word &&& 0xffffffff#64) - 192#64) &&& 0xffffffff#64 == 0#64)

theorem header_test_code (adx : Bool) (test : HeaderTest) :
    instructionAt adx test.offset = some test.check ∧ instructionAt adx (test.offset + 7) = some test.branch := by
  cases adx <;> cases test <;> decide +kernel

private theorem flag_read (test : HeaderTest) (s : Cpu) (live : s.ms = none) :
    let mid := step test.check s
    test.condition.eval mid.flags = test.taken (s.regs.get .r12) ∧
      mid.rip = s.rip + 7#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none := by
  cases test <;>
    simp [HeaderTest.check, HeaderTest.taken, HeaderTest.condition, step, Cpu.stopped, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit,
      Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic, Flags.sub, Flags.subResult, Flags.fromResult,
      Value.isZero, Value.trunc, Size.mask, Oracle.draw]
  all_goals simp only [BitVec.and_assoc,
      show 4294967295#64 &&& 4294967295#64 = 4294967295#64 from rfl,
      show 128#64 &&& 4294967295#64 = 128#64 from rfl,
      show 64#64 &&& 4294967295#64 = 64#64 from rfl,
      show 4294967295#64 &&& 128#64 = 128#64 from rfl,
      show 4294967295#64 &&& 64#64 = 64#64 from rfl]

structure HeaderRoute (s t : Cpu) (test : HeaderTest) : Prop where
  pc : t.rip = s.rip + (if test.taken (s.regs.get .r12) then 13#64 + test.displacement else 13#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem follow_header_test (test : HeaderTest) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 13#64 + test.displacement) = true) :
    HeaderRoute s (execute [test.check, test.branch] s) test := by
  let mid := step test.check s
  obtain ⟨flag, pc, regs, mem, ms⟩ := flag_read test s live
  change test.condition.eval mid.flags = _ at flag
  change mid.rip = _ at pc
  change mid.regs = _ at regs
  change mid.mem = _ at mem
  change mid.ms = _ at ms
  have branchTarget : canonical (mid.rip + (6#64 + test.displacement)) = true := by
    rw [pc, ← BitVec.add_assoc (s.rip + 7#64), BitVec.add_assoc s.rip 7#64 6#64,
      show 7#64 + 6#64 = 13#64 from rfl]
    exact target
  change HeaderRoute s (step test.branch mid) test
  have transition : step test.branch mid =
      { mid with rip := mid.rip + (if test.taken (s.regs.get .r12)
          then 6#64 + test.displacement else 6#64) } := by
    cases taken : test.taken (s.regs.get .r12) <;>
      simp [HeaderTest.branch, step, Cpu.stopped, ms, flag, taken, Cpu.setRipChecked, Cpu.setRip,
        Op.lockIllegal, branchTarget, BitVec.add_assoc]
  rw [transition]
  refine ⟨?_, regs, mem, ms⟩
  rw [pc]
  cases test.taken (s.regs.get .r12) <;>
    simp [BitVec.add_assoc, ← show 7#64 + (6#64 + test.displacement) = 13#64 + test.displacement by
      rw [← BitVec.add_assoc]; rfl]

#print axioms header_test_code
#print axioms follow_header_test

end Crypto.BlsG2Uncompress.X86_64
